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
def q11EdgeS000G028082F01U : Rat := ((19535225873824481278069 : Rat) / 5002389890224093405000)
def q11EdgeS000G028082F01LogArgument : Rat := ((381687714057962309245757541936360291700368761 : Rat) / 25023904613816217267225568754164494025000000)
def q11EdgeS000G028082F01AtanArgument : Rat := ((19535225873824481278069 : Rat) / 250328018050000000000)
theorem q11EdgeS000G028082F01U_exact : q11EdgeS000G028082X + frequencyEdge 1 = q11EdgeS000G028082F01U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 2 + (3 : Int) * 5002389890224093405000) * (5002389890224093405000 : Int) = (19535225873824481278069 : Int) * 5002389890224093405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G028082X + frequencyEdge 1) = N3.frac (19535225873824481278069) (5002389890224093405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082F01U = N3.frac (19535225873824481278069) (5002389890224093405000) := rfl
  have hInt9 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19535225873824481278069 : Int) * 5002389890224093405000 = (19535225873824481278069 : Int) * 5002389890224093405000 := rfl
  have hBridge12 : (q11EdgeS000G028082X + frequencyEdge 1) = q11EdgeS000G028082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082F01LogArgument_exact : q11EdgeS000G028082F01U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082F01LogArgument := by
  have hBridge1 : q11EdgeS000G028082F01U = N3.frac (19535225873824481278069) (5002389890224093405000) := rfl
  have hInt2 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19535225873824481278069 : Int) * (19535225873824481278069 : Int) * (25023904613816217267225568754164494025000000 : Int) = (381625049941341468119955041936360291700368761 : Int) * 5002389890224093405000 * 5002389890224093405000 := rfl
  have hBridge6 : (q11EdgeS000G028082F01U * q11EdgeS000G028082F01U) = N3.frac (381625049941341468119955041936360291700368761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01U ^ 2) = (q11EdgeS000G028082F01U * q11EdgeS000G028082F01U) := pow_two q11EdgeS000G028082F01U
  have hBridge8 : (q11EdgeS000G028082F01U ^ 2) = N3.frac (381625049941341468119955041936360291700368761) (25023904613816217267225568754164494025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381625049941341468119955041936360291700368761 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 25023904613816217267225568754164494025000000) * (25023904613816217267225568754164494025000000 : Int) = (381687714057962309245757541936360291700368761 : Int) * 25023904613816217267225568754164494025000000 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082F01U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (381687714057962309245757541936360291700368761) (25023904613816217267225568754164494025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082F01LogArgument = N3.frac (381687714057962309245757541936360291700368761) (25023904613816217267225568754164494025000000) := rfl
  have hInt23 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381687714057962309245757541936360291700368761 : Int) * 25023904613816217267225568754164494025000000 = (381687714057962309245757541936360291700368761 : Int) * 25023904613816217267225568754164494025000000 := rfl
  have hBridge26 : ((q11EdgeS000G028082F01U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082F01AtanArgument_exact : q11EdgeS000G028082F01U / q11EdgeS000G028082Y = q11EdgeS000G028082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G028082F01U = N3.frac (19535225873824481278069) (5002389890224093405000) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19535225873824481278069 : Int) * 1000477978044818681 * (250328018050000000000 : Int) = (19535225873824481278069 : Int) * 5002389890224093405000 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082F01U / q11EdgeS000G028082Y) = N3.frac (19535225873824481278069) (250328018050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082F01AtanArgument = N3.frac (19535225873824481278069) (250328018050000000000) := rfl
  have hInt10 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19535225873824481278069 : Int) * 250328018050000000000 = (19535225873824481278069 : Int) * 250328018050000000000 := rfl
  have hBridge13 : (q11EdgeS000G028082F01U / q11EdgeS000G028082Y) = q11EdgeS000G028082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082F01LogK : Int := 4
def q11EdgeS000G028082F01LogDown : Rat := ((1048172952679 : Rat) / 1099511627776)
def q11EdgeS000G028082F01LogUp : Rat := ((131021619085 : Rat) / 137438953472)
def q11EdgeS000G028082F01LogY : Rat := ((-51338675097 : Rat) / 2147684580455)
theorem q11EdgeS000G028082F01LogK_exact : logRed q11EdgeS000G028082F01LogArgument = q11EdgeS000G028082F01LogK := by
  have hBridge1 : q11EdgeS000G028082F01LogArgument = N3.frac (381687714057962309245757541936360291700368761) (25023904613816217267225568754164494025000000) := rfl
  have hInt2 : (25023904613816217267225568754164494025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11845040501248634107433059802430982398647159 : Int) * 381687714057962309245757541936360291700368761 + (180671501974530964019674136416482519969307433 : Int) * 25023904613816217267225568754164494025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082F01LogArgument.num = (381687714057962309245757541936360291700368761 : Int) ∧ q11EdgeS000G028082F01LogArgument.den = (25023904613816217267225568754164494025000000 : Nat) := N3.canonical hInt2 (-11845040501248634107433059802430982398647159) (180671501974530964019674136416482519969307433) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381687714057962309245757541936360291700368761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381687714057962309245757541936360291700368761 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381687714057962309245757541936360291700368761 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (381687714057962309245757541936360291700368761 : Int) * 1 * (400382473821059476275609100066631904400000000 : Int) = (381687714057962309245757541936360291700368761 : Int) * 25023904613816217267225568754164494025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082F01LogArgument / pow2z (4 : Int)) = N3.frac (381687714057962309245757541936360291700368761) (400382473821059476275609100066631904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400382473821059476275609100066631904400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400382473821059476275609100066631904399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381687714057962309245757541936360291700368761 : Int) * 3 ≤ (4 : Int) * 400382473821059476275609100066631904400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456466753110350977365163774457446742498893717 rfl
  have hBridge42 : (q11EdgeS000G028082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400382473821059476275609100066631904400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400382473821059476275609100066631904399999999 rfl
  have hInt45 : (2 : Int) * 400382473821059476275609100066631904400000000 ≤ (381687714057962309245757541936360291700368761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344298194531767975186054425675817066301106283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G028082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G028082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381687714057962309245757541936360291700368761 : Int) - (Nat.log2 25023904613816217267225568754164494025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G028082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G028082F01LogDown_exact : rdn (q11EdgeS000G028082F01LogArgument / pow2z q11EdgeS000G028082F01LogK) = q11EdgeS000G028082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G028082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F01LogArgument = N3.frac (381687714057962309245757541936360291700368761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400382473821059476275609100066631904400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381687714057962309245757541936360291700368761 : Int) * 1 * (400382473821059476275609100066631904400000000 : Int) = (381687714057962309245757541936360291700368761 : Int) * 25023904613816217267225568754164494025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F01LogArgument / pow2z q11EdgeS000G028082F01LogK) = N3.frac (381687714057962309245757541936360291700368761) (400382473821059476275609100066631904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400382473821059476275609100066631904400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048172952679 : Int) * 400382473821059476275609100066631904400000000 ≤ (381687714057962309245757541936360291700368761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28246312580229350632548450709787378970305536 rfl
  have hInt18 : (381687714057962309245757541936360291700368761 : Int) * 1099511627776 < ((1048172952679 : Int)+1) * 400382473821059476275609100066631904400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372136161240830125643060649356844525429694463 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082F01LogArgument / pow2z q11EdgeS000G028082F01LogK)) = N3.frac (1048172952679) 1099511627776 := root129_rdn_cert (1048172952679 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082F01LogDown = N3.frac (1048172952679) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048172952679 : Int) * 1099511627776 = (1048172952679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082F01LogArgument / pow2z q11EdgeS000G028082F01LogK)) = q11EdgeS000G028082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082F01LogUp_exact : rup (q11EdgeS000G028082F01LogArgument / pow2z q11EdgeS000G028082F01LogK) = q11EdgeS000G028082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G028082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F01LogArgument = N3.frac (381687714057962309245757541936360291700368761) (25023904613816217267225568754164494025000000) := rfl
  have hInt10 : (25023904613816217267225568754164494025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400382473821059476275609100066631904400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381687714057962309245757541936360291700368761 : Int) * 1 * (400382473821059476275609100066631904400000000 : Int) = (381687714057962309245757541936360291700368761 : Int) * 25023904613816217267225568754164494025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F01LogArgument / pow2z q11EdgeS000G028082F01LogK) = N3.frac (381687714057962309245757541936360291700368761) (400382473821059476275609100066631904400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400382473821059476275609100066631904400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048172952680 : Int)-1) * 400382473821059476275609100066631904400000000 < (381687714057962309245757541936360291700368761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28246312580229350632548450709787378970305535 rfl
  have hInt18 : (381687714057962309245757541936360291700368761 : Int) * 1099511627776 ≤ (1048172952680 : Int) * 400382473821059476275609100066631904400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372136161240830125643060649356844525429694464 rfl
  have hBridge19 : (rup (q11EdgeS000G028082F01LogArgument / pow2z q11EdgeS000G028082F01LogK)) = N3.frac (1048172952680) 1099511627776 := root129_rup_cert (1048172952680 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082F01LogUp = N3.frac (131021619085) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048172952680 : Int) * 137438953472 = (131021619085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082F01LogArgument / pow2z q11EdgeS000G028082F01LogK)) = q11EdgeS000G028082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082F01LogY_exact : logCoordinate q11EdgeS000G028082F01LogDown = q11EdgeS000G028082F01LogY := by
  have hBridge1 : q11EdgeS000G028082F01LogDown = N3.frac (1048172952679) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048172952679 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51338675097 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082F01LogDown - (1 : Rat)) = N3.frac (-51338675097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048172952679 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147684580455 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082F01LogDown + (1 : Rat)) = N3.frac (2147684580455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51338675097 : Int) * 1099511627776 * (2147684580455 : Int) = (-51338675097 : Int) * 1099511627776 * (2147684580455 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082F01LogDown - (1 : Rat)) / (q11EdgeS000G028082F01LogDown + (1 : Rat))) = N3.frac (-51338675097) (2147684580455) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082F01LogDown = ((q11EdgeS000G028082F01LogDown - (1 : Rat)) / (q11EdgeS000G028082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082F01LogDown = N3.frac (-51338675097) (2147684580455) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt23 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51338675097 : Int) * 2147684580455 = (-51338675097 : Int) * 2147684580455 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082F01LogDown = q11EdgeS000G028082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082F01LogH0 : Rat := ((160797190610631686000456625409975179200537785972142116669689998228199289753289641747887915442941620438992323352528790696136668 : Rat) / 160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125)
def q11EdgeS000G028082F01LogH1 : Rat := ((34866122314356855319723518763450621329278431006742881681709942254269369502981900489741105956268401581 : Rat) / 104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375)
def q11EdgeS000G028082F01LogH2 : Rat := ((1511892857832319051254755410574215460403009841975386421570925627829523695328 : Rat) / 7556378778438651872517385757547183432793453761885708218931753373999986828125)
def q11EdgeS000G028082F01LogH3 : Rat := ((234135756296686852266256699692912157509744478407767 : Rat) / 1638221877937033916575786914961562778278774599998125)
def q11EdgeS000G028082F01LogH4 : Rat := ((50761760564412300999711956 : Rat) / 456642356655292767432695475)
def q11EdgeS000G028082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082F01LogP1 : Rat := ((2635659560715327959409 : Rat) / 4612549057124169368007025)
def q11EdgeS000G028082F01LogP2 : Rat := ((6946701319990115550014939689592243951629281 : Rat) / 21275608804377063851633596298202114003620449350625)
def q11EdgeS000G028082F01LogP3 : Rat := ((18309139749465736834753870032139536760584115784768656078583854929 : Rat) / 98134789330372102240485529318794590036278620284229976869243550311688140625)
def q11EdgeS000G028082F01LogP4 : Rat := ((48256659229152413756482712825173169799860928029571588509088797901108684132854456576961 : Rat) / 452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625)
def q11EdgeS000G028082F01LogP5 : Rat := ((127188125265497127588634257089473912848922418551603102537748492693654160386359035765156050474749111292576049 : Rat) / 2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625)
def q11EdgeS000G028082F01LogP6 : Rat := ((335224598365466264588747963673298353675915273765412449896348328347620757827897662519552871418732960310334108036033103502117595041 : Rat) / 9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625)
theorem q11EdgeS000G028082F01LogH6_exact : hsum (q11EdgeS000G028082F01LogY ^ 2) 6 0 = q11EdgeS000G028082F01LogH6 := by
  have hBridge1 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt2 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge6 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge8 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082F01LogH5_exact : hsum (q11EdgeS000G028082F01LogY ^ 2) 5 1 = q11EdgeS000G028082F01LogH5 := by
  have hBridge1 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt2 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge6 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge8 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2635659560715327959409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4612549057124169368007025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH6)) = q11EdgeS000G028082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 5 0 q11EdgeS000G028082F01LogH6 q11EdgeS000G028082F01LogH5 q11EdgeS000G028082F01LogH6_exact hBridge32
theorem q11EdgeS000G028082F01LogH4_exact : hsum (q11EdgeS000G028082F01LogY ^ 2) 4 2 = q11EdgeS000G028082F01LogH4 := by
  have hBridge1 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt2 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge6 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge8 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F01LogH4 = N3.frac (50761760564412300999711956) (456642356655292767432695475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50738039628365863048077275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2635659560715327959409 : Int) * (1 : Int) * (50738039628365863048077275 : Int) = (2635659560715327959409 : Int) * 4612549057124169368007025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH5) = N3.frac (2635659560715327959409) (50738039628365863048077275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50738039628365863048077275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456642356655292767432695475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50738039628365863048077275 + (2635659560715327959409 : Int) * 9) * (456642356655292767432695475 : Int) = (50761760564412300999711956 : Int) * 9 * 50738039628365863048077275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH5)) = N3.frac (50761760564412300999711956) (456642356655292767432695475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456642356655292767432695475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456642356655292767432695475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50761760564412300999711956 : Int) * 456642356655292767432695475 = (50761760564412300999711956 : Int) * 456642356655292767432695475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH5)) = q11EdgeS000G028082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 4 1 q11EdgeS000G028082F01LogH5 q11EdgeS000G028082F01LogH4 q11EdgeS000G028082F01LogH5_exact hBridge32
theorem q11EdgeS000G028082F01LogH3_exact : hsum (q11EdgeS000G028082F01LogY ^ 2) 3 3 = q11EdgeS000G028082F01LogH3 := by
  have hBridge1 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt2 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge6 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge8 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F01LogH3 = N3.frac (234135756296686852266256699692912157509744478407767) (1638221877937033916575786914961562778278774599998125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F01LogH4 = N3.frac (50761760564412300999711956) (456642356655292767432695475) := rfl
  have hInt19 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456642356655292767432695475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234031696848147702367969559280223254039824942856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2635659560715327959409 : Int) * (50761760564412300999711956 : Int) * (234031696848147702367969559280223254039824942856875 : Int) = (14865635505592842612448630384129067131362221556 : Int) * 4612549057124169368007025 * 456642356655292767432695475 := rfl
  have hBridge23 : ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH4) = N3.frac (14865635505592842612448630384129067131362221556) (234031696848147702367969559280223254039824942856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234031696848147702367969559280223254039824942856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1638221877937033916575786914961562778278774599998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234031696848147702367969559280223254039824942856875 + (14865635505592842612448630384129067131362221556 : Int) * 7) * (1638221877937033916575786914961562778278774599998125 : Int) = (234135756296686852266256699692912157509744478407767 : Int) * 7 * 234031696848147702367969559280223254039824942856875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH4)) = N3.frac (234135756296686852266256699692912157509744478407767) (1638221877937033916575786914961562778278774599998125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1638221877937033916575786914961562778278774599998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1638221877937033916575786914961562778278774599998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234135756296686852266256699692912157509744478407767 : Int) * 1638221877937033916575786914961562778278774599998125 = (234135756296686852266256699692912157509744478407767 : Int) * 1638221877937033916575786914961562778278774599998125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH4)) = q11EdgeS000G028082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 3 2 q11EdgeS000G028082F01LogH4 q11EdgeS000G028082F01LogH3 q11EdgeS000G028082F01LogH4_exact hBridge32
theorem q11EdgeS000G028082F01LogH2_exact : hsum (q11EdgeS000G028082F01LogY ^ 2) 2 4 = q11EdgeS000G028082F01LogH2 := by
  have hBridge1 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt2 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge6 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge8 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F01LogH2 = N3.frac (1511892857832319051254755410574215460403009841975386421570925627829523695328) (7556378778438651872517385757547183432793453761885708218931753373999986828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F01LogH3 = N3.frac (234135756296686852266256699692912157509744478407767) (1638221877937033916575786914961562778278774599998125) := rfl
  have hInt19 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1638221877937033916575786914961562778278774599998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7556378778438651872517385757547183432793453761885708218931753373999986828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2635659560715327959409 : Int) * (234135756296686852266256699692912157509744478407767 : Int) * (7556378778438651872517385757547183432793453761885708218931753373999986828125 : Int) = (617102144588676751278259064778773844319089598244777784574953029526329703 : Int) * 4612549057124169368007025 * 1638221877937033916575786914961562778278774599998125 := rfl
  have hBridge23 : ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH3) = N3.frac (617102144588676751278259064778773844319089598244777784574953029526329703) (7556378778438651872517385757547183432793453761885708218931753373999986828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7556378778438651872517385757547183432793453761885708218931753373999986828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7556378778438651872517385757547183432793453761885708218931753373999986828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7556378778438651872517385757547183432793453761885708218931753373999986828125 + (617102144588676751278259064778773844319089598244777784574953029526329703 : Int) * 5) * (7556378778438651872517385757547183432793453761885708218931753373999986828125 : Int) = (1511892857832319051254755410574215460403009841975386421570925627829523695328 : Int) * 5 * 7556378778438651872517385757547183432793453761885708218931753373999986828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH3)) = N3.frac (1511892857832319051254755410574215460403009841975386421570925627829523695328) (7556378778438651872517385757547183432793453761885708218931753373999986828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7556378778438651872517385757547183432793453761885708218931753373999986828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7556378778438651872517385757547183432793453761885708218931753373999986828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1511892857832319051254755410574215460403009841975386421570925627829523695328 : Int) * 7556378778438651872517385757547183432793453761885708218931753373999986828125 = (1511892857832319051254755410574215460403009841975386421570925627829523695328 : Int) * 7556378778438651872517385757547183432793453761885708218931753373999986828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH3)) = q11EdgeS000G028082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 2 3 q11EdgeS000G028082F01LogH3 q11EdgeS000G028082F01LogH2 q11EdgeS000G028082F01LogH3_exact hBridge32
theorem q11EdgeS000G028082F01LogH1_exact : hsum (q11EdgeS000G028082F01LogY ^ 2) 1 5 = q11EdgeS000G028082F01LogH1 := by
  have hBridge1 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt2 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge6 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge8 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F01LogH1 = N3.frac (34866122314356855319723518763450621329278431006742881681709942254269369502981900489741105956268401581) (104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F01LogH2 = N3.frac (1511892857832319051254755410574215460403009841975386421570925627829523695328) (7556378778438651872517385757547183432793453761885708218931753373999986828125) := rfl
  have hInt19 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7556378778438651872517385757547183432793453761885708218931753373999986828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34854167809760286404271774882780523463868737657135828578776753463054616113899831392033955782467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2635659560715327959409 : Int) * (1511892857832319051254755410574215460403009841975386421570925627829523695328 : Int) * (34854167809760286404271774882780523463868737657135828578776753463054616113899831392033955782467578125 : Int) = (3984834865522971817247960223365955136564449869017700977729597071584463027356365902383391266941152 : Int) * 4612549057124169368007025 * 7556378778438651872517385757547183432793453761885708218931753373999986828125 := rfl
  have hBridge23 : ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH2) = N3.frac (3984834865522971817247960223365955136564449869017700977729597071584463027356365902383391266941152) (34854167809760286404271774882780523463868737657135828578776753463054616113899831392033955782467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34854167809760286404271774882780523463868737657135828578776753463054616113899831392033955782467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34854167809760286404271774882780523463868737657135828578776753463054616113899831392033955782467578125 + (3984834865522971817247960223365955136564449869017700977729597071584463027356365902383391266941152 : Int) * 3) * (104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375 : Int) = (34866122314356855319723518763450621329278431006742881681709942254269369502981900489741105956268401581 : Int) * 3 * 34854167809760286404271774882780523463868737657135828578776753463054616113899831392033955782467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH2)) = N3.frac (34866122314356855319723518763450621329278431006742881681709942254269369502981900489741105956268401581) (104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34866122314356855319723518763450621329278431006742881681709942254269369502981900489741105956268401581 : Int) * 104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375 = (34866122314356855319723518763450621329278431006742881681709942254269369502981900489741105956268401581 : Int) * 104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH2)) = q11EdgeS000G028082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 1 4 q11EdgeS000G028082F01LogH2 q11EdgeS000G028082F01LogH1 q11EdgeS000G028082F01LogH2_exact hBridge32
theorem q11EdgeS000G028082F01LogH0_exact : hsum (q11EdgeS000G028082F01LogY ^ 2) 0 6 = q11EdgeS000G028082F01LogH0 := by
  have hBridge1 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt2 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge6 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge8 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082F01LogH0 = N3.frac (160797190610631686000456625409975179200537785972142116669689998228199289753289641747887915442941620438992323352528790696136668) (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082F01LogH1 = N3.frac (34866122314356855319723518763450621329278431006742881681709942254269369502981900489741105956268401581) (104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375) := rfl
  have hInt19 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2635659560715327959409 : Int) * (34866122314356855319723518763450621329278431006742881681709942254269369502981900489741105956268401581 : Int) * (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 : Int) = (30631742874301561034199879508605359880525620170576070561599421840808971258760142679178629085532985871762031885080959808543 : Int) * 4612549057124169368007025 * 104562503429280859212815324648341570391606212971407485736330260389163848341699494176101867347402734375 := rfl
  have hBridge23 : ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH1) = N3.frac (30631742874301561034199879508605359880525620170576070561599421840808971258760142679178629085532985871762031885080959808543) (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 + (30631742874301561034199879508605359880525620170576070561599421840808971258760142679178629085532985871762031885080959808543 : Int) * 1) * (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 : Int) = (160797190610631686000456625409975179200537785972142116669689998228199289753289641747887915442941620438992323352528790696136668 : Int) * 1 * 160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH1)) = N3.frac (160797190610631686000456625409975179200537785972142116669689998228199289753289641747887915442941620438992323352528790696136668) (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160797190610631686000456625409975179200537785972142116669689998228199289753289641747887915442941620438992323352528790696136668 : Int) * 160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 = (160797190610631686000456625409975179200537785972142116669689998228199289753289641747887915442941620438992323352528790696136668 : Int) * 160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082F01LogY ^ 2) * q11EdgeS000G028082F01LogH1)) = q11EdgeS000G028082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 0 5 q11EdgeS000G028082F01LogH1 q11EdgeS000G028082F01LogH0 q11EdgeS000G028082F01LogH1_exact hBridge32
theorem q11EdgeS000G028082F01LogP0_exact : (q11EdgeS000G028082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082F01LogP0 := by
  have hBridge1 : q11EdgeS000G028082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082F01LogP1_exact : (q11EdgeS000G028082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082F01LogP1 := by
  have hBridge1 : q11EdgeS000G028082F01LogP1 = N3.frac (2635659560715327959409) (4612549057124169368007025) := rfl
  have hBridge2 : q11EdgeS000G028082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt4 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge8 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge10 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2635659560715327959409 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 1 * 4612549057124169368007025 := rfl
  have hBridge15 : (q11EdgeS000G028082F01LogP0 * (q11EdgeS000G028082F01LogY ^ 2)) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2635659560715327959409 : Int) * 4612549057124169368007025 = (2635659560715327959409 : Int) * 4612549057124169368007025 := rfl
  have hBridge19 : (q11EdgeS000G028082F01LogP0 * (q11EdgeS000G028082F01LogY ^ 2)) = q11EdgeS000G028082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 0 q11EdgeS000G028082F01LogP0 q11EdgeS000G028082F01LogP1 q11EdgeS000G028082F01LogP0_exact hBridge19
theorem q11EdgeS000G028082F01LogP2_exact : (q11EdgeS000G028082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082F01LogP2 := by
  have hBridge1 : q11EdgeS000G028082F01LogP2 = N3.frac (6946701319990115550014939689592243951629281) (21275608804377063851633596298202114003620449350625) := rfl
  have hBridge2 : q11EdgeS000G028082F01LogP1 = N3.frac (2635659560715327959409) (4612549057124169368007025) := rfl
  have hBridge3 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt4 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge8 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge10 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge9.trans hBridge8
  have hInt11 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21275608804377063851633596298202114003620449350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2635659560715327959409 : Int) * (2635659560715327959409 : Int) * (21275608804377063851633596298202114003620449350625 : Int) = (6946701319990115550014939689592243951629281 : Int) * 4612549057124169368007025 * 4612549057124169368007025 := rfl
  have hBridge15 : (q11EdgeS000G028082F01LogP1 * (q11EdgeS000G028082F01LogY ^ 2)) = N3.frac (6946701319990115550014939689592243951629281) (21275608804377063851633596298202114003620449350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21275608804377063851633596298202114003620449350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21275608804377063851633596298202114003620449350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6946701319990115550014939689592243951629281 : Int) * 21275608804377063851633596298202114003620449350625 = (6946701319990115550014939689592243951629281 : Int) * 21275608804377063851633596298202114003620449350625 := rfl
  have hBridge19 : (q11EdgeS000G028082F01LogP1 * (q11EdgeS000G028082F01LogY ^ 2)) = q11EdgeS000G028082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 1 q11EdgeS000G028082F01LogP1 q11EdgeS000G028082F01LogP2 q11EdgeS000G028082F01LogP1_exact hBridge19
theorem q11EdgeS000G028082F01LogP3_exact : (q11EdgeS000G028082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082F01LogP3 := by
  have hBridge1 : q11EdgeS000G028082F01LogP3 = N3.frac (18309139749465736834753870032139536760584115784768656078583854929) (98134789330372102240485529318794590036278620284229976869243550311688140625) := rfl
  have hBridge2 : q11EdgeS000G028082F01LogP2 = N3.frac (6946701319990115550014939689592243951629281) (21275608804377063851633596298202114003620449350625) := rfl
  have hBridge3 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt4 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge8 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge10 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge9.trans hBridge8
  have hInt11 : (21275608804377063851633596298202114003620449350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98134789330372102240485529318794590036278620284229976869243550311688140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6946701319990115550014939689592243951629281 : Int) * (2635659560715327959409 : Int) * (98134789330372102240485529318794590036278620284229976869243550311688140625 : Int) = (18309139749465736834753870032139536760584115784768656078583854929 : Int) * 21275608804377063851633596298202114003620449350625 * 4612549057124169368007025 := rfl
  have hBridge15 : (q11EdgeS000G028082F01LogP2 * (q11EdgeS000G028082F01LogY ^ 2)) = N3.frac (18309139749465736834753870032139536760584115784768656078583854929) (98134789330372102240485529318794590036278620284229976869243550311688140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98134789330372102240485529318794590036278620284229976869243550311688140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98134789330372102240485529318794590036278620284229976869243550311688140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18309139749465736834753870032139536760584115784768656078583854929 : Int) * 98134789330372102240485529318794590036278620284229976869243550311688140625 = (18309139749465736834753870032139536760584115784768656078583854929 : Int) * 98134789330372102240485529318794590036278620284229976869243550311688140625 := rfl
  have hBridge19 : (q11EdgeS000G028082F01LogP2 * (q11EdgeS000G028082F01LogY ^ 2)) = q11EdgeS000G028082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 2 q11EdgeS000G028082F01LogP2 q11EdgeS000G028082F01LogP3 q11EdgeS000G028082F01LogP2_exact hBridge19
theorem q11EdgeS000G028082F01LogP4_exact : (q11EdgeS000G028082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082F01LogP4 := by
  have hBridge1 : q11EdgeS000G028082F01LogP4 = N3.frac (48256659229152413756482712825173169799860928029571588509088797901108684132854456576961) (452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625) := rfl
  have hBridge2 : q11EdgeS000G028082F01LogP3 = N3.frac (18309139749465736834753870032139536760584115784768656078583854929) (98134789330372102240485529318794590036278620284229976869243550311688140625) := rfl
  have hBridge3 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt4 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge8 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge10 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge9.trans hBridge8
  have hInt11 : (98134789330372102240485529318794590036278620284229976869243550311688140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18309139749465736834753870032139536760584115784768656078583854929 : Int) * (2635659560715327959409 : Int) * (452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625 : Int) = (48256659229152413756482712825173169799860928029571588509088797901108684132854456576961 : Int) * 98134789330372102240485529318794590036278620284229976869243550311688140625 * 4612549057124169368007025 := rfl
  have hBridge15 : (q11EdgeS000G028082F01LogP3 * (q11EdgeS000G028082F01LogY ^ 2)) = N3.frac (48256659229152413756482712825173169799860928029571588509088797901108684132854456576961) (452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48256659229152413756482712825173169799860928029571588509088797901108684132854456576961 : Int) * 452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625 = (48256659229152413756482712825173169799860928029571588509088797901108684132854456576961 : Int) * 452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625 := rfl
  have hBridge19 : (q11EdgeS000G028082F01LogP3 * (q11EdgeS000G028082F01LogY ^ 2)) = q11EdgeS000G028082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 3 q11EdgeS000G028082F01LogP3 q11EdgeS000G028082F01LogP4 q11EdgeS000G028082F01LogP3_exact hBridge19
theorem q11EdgeS000G028082F01LogP5_exact : (q11EdgeS000G028082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082F01LogP5 := by
  have hBridge1 : q11EdgeS000G028082F01LogP5 = N3.frac (127188125265497127588634257089473912848922418551603102537748492693654160386359035765156050474749111292576049) (2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625) := rfl
  have hBridge2 : q11EdgeS000G028082F01LogP4 = N3.frac (48256659229152413756482712825173169799860928029571588509088797901108684132854456576961) (452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625) := rfl
  have hBridge3 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt4 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge8 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge10 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge9.trans hBridge8
  have hInt11 : (452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48256659229152413756482712825173169799860928029571588509088797901108684132854456576961 : Int) * (2635659560715327959409 : Int) * (2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625 : Int) = (127188125265497127588634257089473912848922418551603102537748492693654160386359035765156050474749111292576049 : Int) * 452651529996886836419113959516630174855438151391374397126970824195514494985712096000440984187890625 * 4612549057124169368007025 := rfl
  have hBridge15 : (q11EdgeS000G028082F01LogP4 * (q11EdgeS000G028082F01LogY ^ 2)) = N3.frac (127188125265497127588634257089473912848922418551603102537748492693654160386359035765156050474749111292576049) (2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127188125265497127588634257089473912848922418551603102537748492693654160386359035765156050474749111292576049 : Int) * 2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625 = (127188125265497127588634257089473912848922418551603102537748492693654160386359035765156050474749111292576049 : Int) * 2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625 := rfl
  have hBridge19 : (q11EdgeS000G028082F01LogP4 * (q11EdgeS000G028082F01LogY ^ 2)) = q11EdgeS000G028082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 4 q11EdgeS000G028082F01LogP4 q11EdgeS000G028082F01LogP5 q11EdgeS000G028082F01LogP4_exact hBridge19
theorem q11EdgeS000G028082F01LogP6_exact : (q11EdgeS000G028082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082F01LogP6 := by
  have hBridge1 : q11EdgeS000G028082F01LogP6 = N3.frac (335224598365466264588747963673298353675915273765412449896348328347620757827897662519552871418732960310334108036033103502117595041) (9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625) := rfl
  have hBridge2 : q11EdgeS000G028082F01LogP5 = N3.frac (127188125265497127588634257089473912848922418551603102537748492693654160386359035765156050474749111292576049) (2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625) := rfl
  have hBridge3 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hInt4 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge8 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge10 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge9.trans hBridge8
  have hInt11 : (2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127188125265497127588634257089473912848922418551603102537748492693654160386359035765156050474749111292576049 : Int) * (2635659560715327959409 : Int) * (9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625 : Int) = (335224598365466264588747963673298353675915273765412449896348328347620757827897662519552871418732960310334108036033103502117595041 : Int) * 2087877387892953044667823708187877582346198186389240787001667516965694555610790670197516062517611525365202095073294931640625 * 4612549057124169368007025 := rfl
  have hBridge15 : (q11EdgeS000G028082F01LogP5 * (q11EdgeS000G028082F01LogY ^ 2)) = N3.frac (335224598365466264588747963673298353675915273765412449896348328347620757827897662519552871418732960310334108036033103502117595041) (9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (335224598365466264588747963673298353675915273765412449896348328347620757827897662519552871418732960310334108036033103502117595041 : Int) * 9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625 = (335224598365466264588747963673298353675915273765412449896348328347620757827897662519552871418732960310334108036033103502117595041 : Int) * 9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625 := rfl
  have hBridge19 : (q11EdgeS000G028082F01LogP5 * (q11EdgeS000G028082F01LogY ^ 2)) = q11EdgeS000G028082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01LogY ^ 2) 5 q11EdgeS000G028082F01LogP5 q11EdgeS000G028082F01LogP6 q11EdgeS000G028082F01LogP5_exact hBridge19
def q11EdgeS000G028082F01LogPositive : QI := ⟨((1497958819289 : Rat) / 549755813888), ((748979409645 : Rat) / 274877906944)⟩
theorem q11EdgeS000G028082F01LogPositive_exact : logPos q11EdgeS000G028082F01LogArgument q11EdgeS000G028082F01LogK = q11EdgeS000G028082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082F01LogArgument q11EdgeS000G028082F01LogK q11EdgeS000G028082F01LogDown q11EdgeS000G028082F01LogUp q11EdgeS000G028082F01LogY q11EdgeS000G028082F01LogH0 q11EdgeS000G028082F01LogP6 q11EdgeS000G028082F01LogPositive
    q11EdgeS000G028082F01LogDown_exact q11EdgeS000G028082F01LogUp_exact q11EdgeS000G028082F01LogY_exact q11EdgeS000G028082F01LogH0_exact q11EdgeS000G028082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F01LogDown = N3.frac (1048172952679) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082F01LogUp = N3.frac (131021619085) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G028082F01LogY = N3.frac (-51338675097) (2147684580455) := rfl
  have hBridge7 : q11EdgeS000G028082F01LogH0 = N3.frac (160797190610631686000456625409975179200537785972142116669689998228199289753289641747887915442941620438992323352528790696136668) (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125) := rfl
  have hBridge8 : q11EdgeS000G028082F01LogP6 = N3.frac (335224598365466264588747963673298353675915273765412449896348328347620757827897662519552871418732960310334108036033103502117595041) (9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048172952679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048172952678 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147684580455 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147684580454 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51338675097 : Int) * 1 < (0 : Int) * 2147684580455 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51338675096 rfl
  have hBridge16 : q11EdgeS000G028082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082F01LogY) = N3.frac (51338675097) (2147684580455) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51338675097) (2147684580455))
  have hInt18 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51338675097 : Int) * (160797190610631686000456625409975179200537785972142116669689998228199289753289641747887915442941620438992323352528790696136668 : Int) * (345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875 : Int) = (-8255114725269599161510766085563750147810761601695528420815082486748029000010298204630344876897788693656121398672641378887276851560156796 : Int) * 2147684580455 * 160766558867757384439422425530466573840657260351971540599128398806358480782030881605208736813856087453120561320643709736328125 := rfl
  have hBridge22 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0) = N3.frac (-8255114725269599161510766085563750147810761601695528420815082486748029000010298204630344876897788693656121398672641378887276851560156796) (345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8255114725269599161510766085563750147810761601695528420815082486748029000010298204630344876897788693656121398672641378887276851560156796 : Int) * (345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875 : Int) = (-16510229450539198323021532171127500295621523203391056841630164973496058000020596409260689753795577387312242797345282757774553703120313592 : Int) * 1 * 345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0)) = N3.frac (-16510229450539198323021532171127500295621523203391056841630164973496058000020596409260689753795577387312242797345282757774553703120313592) (345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20683140783598804271236844487137245212197312641465322269763026583771780022512134697587436732088973878870023235514940652969060001107151974463070126861536865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51338675097 : Int) * (335224598365466264588747963673298353675915273765412449896348328347620757827897662519552871418732960310334108036033103502117595041 : Int) * (20683140783598804271236844487137245212197312641465322269763026583771780022512134697587436732088973878870023235514940652969060001107151974463070126861536865234375 : Int) = (17209986740006989822635968029043822833712809873942317561427418155777576959099357538657079275479748888777239063979200269431788063296917393977 : Int) * 2147684580455 * 9630436876916514198858675293304265356202292938376118053053159635588850010889032849801867453659849896326392366558050217125061796697934506269775390625 := rfl
  have hBridge32 : ((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) = N3.frac (17209986740006989822635968029043822833712809873942317561427418155777576959099357538657079275479748888777239063979200269431788063296917393977) (20683140783598804271236844487137245212197312641465322269763026583771780022512134697587436732088973878870023235514940652969060001107151974463070126861536865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147684580455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51338675097 : Int) * (-51338675097 : Int) * (4612549057124169368007025 : Int) = (2635659560715327959409 : Int) * 2147684580455 * 2147684580455 := rfl
  have hBridge37 : (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) = N3.frac (2635659560715327959409) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082F01LogY ^ 2) = (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogY) := pow_two q11EdgeS000G028082F01LogY
  have hBridge39 : (q11EdgeS000G028082F01LogY ^ 2) = N3.frac (2635659560715327959409) (4612549057124169368007025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4612549057124169368007025 - (2635659560715327959409 : Int) * 1) * (4612549057124169368007025 : Int) = (4609913397563454040047616 : Int) * 1 * 4612549057124169368007025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2)) = N3.frac (4609913397563454040047616) (4612549057124169368007025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20683140783598804271236844487137245212197312641465322269763026583771780022512134697587436732088973878870023235514940652969060001107151974463070126861536865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4612549057124169368007025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20671322217101887379011738370455421823346162999441125933618254219876098541262035855003512428836402116110017991094663741731237362076235150263391040307200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4609913397563454040047616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17209986740006989822635968029043822833712809873942317561427418155777576959099357538657079275479748888777239063979200269431788063296917393977 : Int) * 4612549057124169368007025 * (20671322217101887379011738370455421823346162999441125933618254219876098541262035855003512428836402116110017991094663741731237362076235150263391040307200000000000 : Int) = (17209986740006989822635968029043822833712809873942317561427418155777576959099357538657079275479748888777239063979200269431788063296917393977 : Int) * 20683140783598804271236844487137245212197312641465322269763026583771780022512134697587436732088973878870023235514940652969060001107151974463070126861536865234375 * (4609913397563454040047616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2))) = N3.frac (17209986740006989822635968029043822833712809873942317561427418155777576959099357538657079275479748888777239063979200269431788063296917393977) (20671322217101887379011738370455421823346162999441125933618254219876098541262035855003512428836402116110017991094663741731237362076235150263391040307200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20671322217101887379011738370455421823346162999441125933618254219876098541262035855003512428836402116110017991094663741731237362076235150263391040307200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10335661108550943689505869185227710911673081499720562966809127109938049270631017927501756214418201058055008995547331870865618681038117575131695520153600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17209986740006989822635968029043822833712809873942317561427418155777576959099357538657079275479748888777239063979200269431788063296917393977 : Int) * (10335661108550943689505869185227710911673081499720562966809127109938049270631017927501756214418201058055008995547331870865618681038117575131695520153600000000000 : Int) = (17209986740006989822635968029043822833712809873942317561427418155777576959099357538657079275479748888777239063979200269431788063296917393977 : Int) * 1 * 20671322217101887379011738370455421823346162999441125933618254219876098541262035855003512428836402116110017991094663741731237362076235150263391040307200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2)))) = N3.frac (17209986740006989822635968029043822833712809873942317561427418155777576959099357538657079275479748888777239063979200269431788063296917393977) (10335661108550943689505869185227710911673081499720562966809127109938049270631017927501756214418201058055008995547331870865618681038117575131695520153600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G028082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G028082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G028082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G028082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((131021619085 : Int) * 1099511627776 - (1048172952679 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G028082F01LogUp - q11EdgeS000G028082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048172952679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048172952679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048172952679 : Int) = (1 : Int) * 1099511627776 * (1048172952679 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082F01LogUp - q11EdgeS000G028082F01LogDown) / q11EdgeS000G028082F01LogDown) = N3.frac (1) (1048172952679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10335661108550943689505869185227710911673081499720562966809127109938049270631017927501756214418201058055008995547331870865618681038117575131695520153600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (159169181071684532818390385452506748039765455095696669688860557493045958767717676083527045702040296294047138531428910811330527687987010657028111010365440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16510229450539198323021532171127500295621523203391056841630164973496058000020596409260689753795577387312242797345282757774553703120313592 : Int) * 10335661108550943689505869185227710911673081499720562966809127109938049270631017927501756214418201058055008995547331870865618681038117575131695520153600000000000 - (17209986740006989822635968029043822833712809873942317561427418155777576959099357538657079275479748888777239063979200269431788063296917393977 : Int) * 345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875) * (159169181071684532818390385452506748039765455095696669688860557493045958767717676083527045702040296294047138531428910811330527687987010657028111010365440000000000 : Int) = (-7611072794088735471160667519209281841675381400586108609459192467736556980819770479853460884092057463166023651835311450718907643541189784910878183435481381066913 : Int) * 345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875 * 10335661108550943689505869185227710911673081499720562966809127109938049270631017927501756214418201058055008995547331870865618681038117575131695520153600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2))))) = N3.frac (-7611072794088735471160667519209281841675381400586108609459192467736556980819770479853460884092057463166023651835311450718907643541189784910878183435481381066913) (159169181071684532818390385452506748039765455095696669688860557493045958767717676083527045702040296294047138531428910811330527687987010657028111010365440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (159169181071684532818390385452506748039765455095696669688860557493045958767717676083527045702040296294047138531428910811330527687987010657028111010365440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7611072794088735471160667519209281841675381400586108609459192467736556980819770479853460884092057463166023651835311450718907643541189784910878183435481381066913 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 159169181071684532818390385452506748039765455095696669688860557493045958767717676083527045702040296294047138531428910811330527687987010657028111010365440000000000) * (7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000 : Int) = (21176738455732688330025288344164541274300174668019370224907825347012501302469839219038661938782826093575893094481063757193352509246989785747858417564329540148158700203779 : Int) * 159169181071684532818390385452506748039765455095696669688860557493045958767717676083527045702040296294047138531428910811330527687987010657028111010365440000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2))))) + ((q11EdgeS000G028082F01LogK : Rat) * L2.lo)) = N3.frac (21176738455732688330025288344164541274300174668019370224907825347012501302469839219038661938782826093575893094481063757193352509246989785747858417564329540148158700203779) (7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10335661108550943689505869185227710911673081499720562966809127109938049270631017927501756214418201058055008995547331870865618681038117575131695520153600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16510229450539198323021532171127500295621523203391056841630164973496058000020596409260689753795577387312242797345282757774553703120313592 : Int) * 10335661108550943689505869185227710911673081499720562966809127109938049270631017927501756214418201058055008995547331870865618681038117575131695520153600000000000 + (17209986740006989822635968029043822833712809873942317561427418155777576959099357538657079275479748888777239063979200269431788063296917393977 : Int) * 345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875) * (795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000 : Int) = (-38055363970443677353152999638085332775690967926457794330904189618095667999639030003277557568758986254876928050752675924722843401853152083061895555429681626662107 : Int) * 345275859533093578026509097337918584459373266220473703803739074529109936584687174263136502866767024612503022220460786475600667812841796875 * 10335661108550943689505869185227710911673081499720562966809127109938049270631017927501756214418201058055008995547331870865618681038117575131695520153600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2))))) = N3.frac (-38055363970443677353152999638085332775690967926457794330904189618095667999639030003277557568758986254876928050752675924722843401853152083061895555429681626662107) (795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048172952679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38055363970443677353152999638085332775690967926457794330904189618095667999639030003277557568758986254876928050752675924722843401853152083061895555429681626662107 : Int) * 1048172952679 + (1 : Int) * 795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000) * (795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000 : Int) = (-38055363969684407708459021143451614609105193344204419857138487943361562334297675109136186510659364275640281847380169017516166727312022370313394887832881626662107 : Int) * 795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000 * 1048172952679 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2))))) + ((q11EdgeS000G028082F01LogUp - q11EdgeS000G028082F01LogDown) / q11EdgeS000G028082F01LogDown)) = N3.frac (-38055363969684407708459021143451614609105193344204419857138487943361562334297675109136186510659364275640281847380169017516166727312022370313394887832881626662107) (795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38055363969684407708459021143451614609105193344204419857138487943361562334297675109136186510659364275640281847380169017516166727312022370313394887832881626662107 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000) * (7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000 : Int) = (21176738455740103072706222915199975700624779368876560245913223623352688372426659418647959175942545591250310841803692606431236437577287683896956138102457132841645225791741 : Int) * 795845905358422664091951927262533740198827275478483348444302787465229793838588380417635228510201481470235692657144554056652638439935053285140555051827200000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2))))) + ((q11EdgeS000G028082F01LogUp - q11EdgeS000G028082F01LogDown) / q11EdgeS000G028082F01LogDown)) + ((q11EdgeS000G028082F01LogK : Rat) * L2.hi)) = N3.frac (21176738455740103072706222915199975700624779368876560245913223623352688372426659418647959175942545591250310841803692606431236437577287683896956138102457132841645225791741) (7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995917638578 : Int) * 7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000 ≤ (21176738455732688330025288344164541274300174668019370224907825347012501302469839219038661938782826093575893094481063757193352509246989785747858417564329540148158700203779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6138643880963447193672077232208659822800135416575843216778711021871771978101540128840524593093646319087187646501808071784031260898948619225874185999516670233431196565504 rfl
  have hInt115 : (21176738455732688330025288344164541274300174668019370224907825347012501302469839219038661938782826093575893094481063757193352509246989785747858417564329540148158700203779 : Int) * 1099511627776 < ((2995917638578 : Int)+1) * 7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1633288788552399135350890807464521233829037195518720732872683386968362727353424523675444435326290023395582789603119213925467161366042135511826546928483329766568803434495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2))))) + ((q11EdgeS000G028082F01LogK : Rat) * L2.lo))) = N3.frac (2995917638578) 1099511627776 := root129_rdn_cert (2995917638578 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995917638580 : Int)-1) * 7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000 < (21176738455740103072706222915199975700624779368876560245913223623352688372426659418647959175942545591250310841803692606431236437577287683896956138102457132841645225791741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6519307006102153264771917056010338365401505313470370169111069825603000978022219929227255352237813808331129075440335870269696611539850119055989566667210652176205286998015 rfl
  have hInt119 : (21176738455740103072706222915199975700624779368876560245913223623352688372426659418647959175942545591250310841803692606431236437577287683896956138102457132841645225791741 : Int) * 1099511627776 ≤ (2995917638580 : Int) * 7771932669515846329022968039673181056629172612094563949651394408840134705454964652515969028419936342482770436104927285709498422264990754737700732928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1252625663413693064251050983662842691227667298624193780540324583237133727432744723288713676182122534151641360664591415439801810725140635681711166260789347823794713001984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2))))) + ((q11EdgeS000G028082F01LogUp - q11EdgeS000G028082F01LogDown) / q11EdgeS000G028082F01LogDown)) + ((q11EdgeS000G028082F01LogK : Rat) * L2.hi))) = N3.frac (2995917638580) 1099511627776 := root129_rup_cert (2995917638580 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082F01LogPositive.lo = N3.frac (1497958819289) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G028082F01LogPositive.hi = N3.frac (748979409645) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995917638578 : Int) * 549755813888 = (1497958819289 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2))))) + ((q11EdgeS000G028082F01LogK : Rat) * L2.lo))) = q11EdgeS000G028082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995917638580 : Int) * 274877906944 = (748979409645 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082F01LogY * q11EdgeS000G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082F01LogY) * q11EdgeS000G028082F01LogP6) / ((1 : Rat) - (q11EdgeS000G028082F01LogY ^ 2))))) + ((q11EdgeS000G028082F01LogUp - q11EdgeS000G028082F01LogDown) / q11EdgeS000G028082F01LogDown)) + ((q11EdgeS000G028082F01LogK : Rat) * L2.hi))) = q11EdgeS000G028082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082F01LogValue : QI := ⟨((1497958819289 : Rat) / 549755813888), ((748979409645 : Rat) / 274877906944)⟩
theorem q11EdgeS000G028082F01LogValue_exact : logI q11EdgeS000G028082F01LogArgument = q11EdgeS000G028082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082F01LogArgument q11EdgeS000G028082F01LogK q11EdgeS000G028082F01LogPositive q11EdgeS000G028082F01LogValue q11EdgeS000G028082F01LogK_exact q11EdgeS000G028082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F01LogArgument = N3.frac (381687714057962309245757541936360291700368761) (25023904613816217267225568754164494025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25023904613816217267225568754164494025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25023904613816217267225568754164494024999999 rfl
  have hInt7 : (0 : Int) * 25023904613816217267225568754164494025000000 < (381687714057962309245757541936360291700368761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381687714057962309245757541936360291700368760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082F01LogPositive.lo = N3.frac (1497958819289) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G028082F01LogPositive.hi = N3.frac (748979409645) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G028082F01LogValue.lo = N3.frac (1497958819289) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G028082F01LogValue.hi = N3.frac (748979409645) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497958819289 : Int) * 549755813888 = (1497958819289 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G028082F01LogPositive.lo = q11EdgeS000G028082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748979409645 : Int) * 274877906944 = (748979409645 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G028082F01LogPositive.hi = q11EdgeS000G028082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082F01AtanMagnitude : Rat := ((19535225873824481278069 : Rat) / 250328018050000000000)
def q11EdgeS000G028082F01AtanReduced : Rat := ((250328018050000000000 : Rat) / 19535225873824481278069)
def q11EdgeS000G028082F01AtanRatio : Rat := ((250328018050000000000 : Rat) / 19535225873824481278069)
def q11EdgeS000G028082F01AtanDown : Rat := ((14089346515 : Rat) / 1099511627776)
def q11EdgeS000G028082F01AtanUp : Rat := ((3522336629 : Rat) / 274877906944)
def q11EdgeS000G028082F01AtanIndex : Nat := 0
theorem q11EdgeS000G028082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082F01AtanArgument = q11EdgeS000G028082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082F01AtanArgument = N3.frac (19535225873824481278069) (250328018050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (0 : Int) * 250328018050000000000 ≤ (19535225873824481278069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19535225873824481278069 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082F01AtanMagnitude = N3.frac (19535225873824481278069) (250328018050000000000) := rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19535225873824481278069 : Int) * 250328018050000000000 = (19535225873824481278069 : Int) * 250328018050000000000 := rfl
  have hBridge11 : q11EdgeS000G028082F01AtanArgument = q11EdgeS000G028082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082F01AtanMagnitude = q11EdgeS000G028082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G028082F01AtanMagnitude = N3.frac (19535225873824481278069) (250328018050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt5 : (1 : Int) * 250328018050000000000 < (19535225873824481278069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19284897855774481278068 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (250328018050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 250328018050000000000 * (19535225873824481278069 : Int) = (250328018050000000000 : Int) * 1 * (19535225873824481278069 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082F01AtanMagnitude) = N3.frac (250328018050000000000) (19535225873824481278069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082F01AtanReduced = N3.frac (250328018050000000000) (19535225873824481278069) := rfl
  have hInt14 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250328018050000000000 : Int) * 19535225873824481278069 = (250328018050000000000 : Int) * 19535225873824481278069 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082F01AtanMagnitude) = q11EdgeS000G028082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082F01AtanIndex_exact : atIdx q11EdgeS000G028082F01AtanReduced = q11EdgeS000G028082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G028082F01AtanReduced = N3.frac (250328018050000000000) (19535225873824481278069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19535225873824481278069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19535225873824481278068 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (250328018050000000000 : Int) * 8 < (1 : Int) * 19535225873824481278069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17532601729424481278068 rfl
  have hBridge13 : q11EdgeS000G028082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082F01AtanIndex]
theorem q11EdgeS000G028082F01AtanRatio_exact : (q11EdgeS000G028082F01AtanReduced - (q11EdgeS000G028082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082F01AtanReduced * ((q11EdgeS000G028082F01AtanIndex : Rat) / 4)) = q11EdgeS000G028082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G028082F01AtanReduced = N3.frac (250328018050000000000) (19535225873824481278069) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((250328018050000000000 : Int) * 1 - (0 : Int) * 19535225873824481278069) * (19535225873824481278069 : Int) = (250328018050000000000 : Int) * 19535225873824481278069 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082F01AtanReduced - ((q11EdgeS000G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (250328018050000000000) (19535225873824481278069) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250328018050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19535225873824481278069 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082F01AtanReduced * ((q11EdgeS000G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082F01AtanReduced * ((q11EdgeS000G028082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (250328018050000000000 : Int) * 1 * (19535225873824481278069 : Int) = (250328018050000000000 : Int) * 19535225873824481278069 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082F01AtanReduced - ((q11EdgeS000G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082F01AtanReduced * ((q11EdgeS000G028082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (250328018050000000000) (19535225873824481278069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082F01AtanRatio = N3.frac (250328018050000000000) (19535225873824481278069) := rfl
  have hInt35 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19535225873824481278069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (250328018050000000000 : Int) * 19535225873824481278069 = (250328018050000000000 : Int) * 19535225873824481278069 := rfl
  have hBridge38 : ((q11EdgeS000G028082F01AtanReduced - ((q11EdgeS000G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082F01AtanReduced * ((q11EdgeS000G028082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082F01AtanDown_exact : rdn q11EdgeS000G028082F01AtanRatio = q11EdgeS000G028082F01AtanDown := by
  have hBridge1 : q11EdgeS000G028082F01AtanRatio = N3.frac (250328018050000000000) (19535225873824481278069) := rfl
  have hInt2 : 0 < (19535225873824481278069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14089346515 : Int) * 19535225873824481278069 ≤ (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18988624339955788920465 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 < ((14089346515 : Int)+1) * 19535225873824481278069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546601533868692357603 rfl
  have hBridge5 : (rdn q11EdgeS000G028082F01AtanRatio) = N3.frac (14089346515) 1099511627776 := root129_rdn_cert (14089346515 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14089346515 : Int) * 1099511627776 = (14089346515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082F01AtanRatio) = q11EdgeS000G028082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082F01AtanUp_exact : rup q11EdgeS000G028082F01AtanRatio = q11EdgeS000G028082F01AtanUp := by
  have hBridge1 : q11EdgeS000G028082F01AtanRatio = N3.frac (250328018050000000000) (19535225873824481278069) := rfl
  have hInt2 : 0 < (19535225873824481278069 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14089346516 : Int)-1) * 19535225873824481278069 < (250328018050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18988624339955788920464 rfl
  have hInt4 : (250328018050000000000 : Int) * 1099511627776 ≤ (14089346516 : Int) * 19535225873824481278069 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546601533868692357604 rfl
  have hBridge5 : (rup q11EdgeS000G028082F01AtanRatio) = N3.frac (14089346516) 1099511627776 := root129_rup_cert (14089346516 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082F01AtanUp = N3.frac (3522336629) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14089346516 : Int) * 274877906944 = (3522336629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082F01AtanRatio) = q11EdgeS000G028082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082F01AtanH0 : Rat := ((1789401227902692721873201831850490988261030583682648851742625476375486643397160071992673143579763003450721655343441116443593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G028082F01AtanH1 : Rat := ((493364398953721377696112860708360366615531497973990423123921250270943692252342603730030307719811871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G028082F01AtanH2 : Rat := ((1224281423726151432542716957285985902721812151863941246346110599990344580893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G028082F01AtanH3 : Rat := ((144670185850082641447708815087540896475409286154799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G028082F01AtanH4 : Rat := ((13296397428593943237960911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G028082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082F01AtanP1 : Rat := ((198509685219742645225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G028082F01AtanP2 : Rat := ((39406095126041311617649838380480215300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G028082F01AtanP3 : Rat := ((7822491539209695647190807454700936971579701569061856095765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G028082F01AtanP4 : Rat := ((1552840333082616814945838650209211137832773762289399068787499332709954359125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G028082F01AtanP5 : Rat := ((308253845716750585314246019895118587172691057316239268208747727824980072976965907033936078398916015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G028082F01AtanP6 : Rat := ((61191373881007273372874413130403182065477277800555489333121531840211002614903971529917964139382670314114616171054931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G028082F01AtanH6_exact : hsum (-q11EdgeS000G028082F01AtanDown ^ 2) 6 0 = q11EdgeS000G028082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge8 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (-198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082F01AtanH5_exact : hsum (-q11EdgeS000G028082F01AtanDown ^ 2) 5 1 = q11EdgeS000G028082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge8 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (-198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-198509685219742645225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH6)) = q11EdgeS000G028082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F01AtanDown ^ 2) 5 0 q11EdgeS000G028082F01AtanH6 q11EdgeS000G028082F01AtanH5 q11EdgeS000G028082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2ecaa5a59faa5b93 : q11EdgeS000G028082F01AtanH4 = N3.frac (13296397428593943237960911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanH4_exact : hsum (-q11EdgeS000G028082F01AtanDown ^ 2) 4 2 = q11EdgeS000G028082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge8 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (-198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F01AtanH4 = N3.frac (13296397428593943237960911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2ecaa5a59faa5b93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-198509685219742645225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-198509685219742645225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH5) = N3.frac (-198509685219742645225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-198509685219742645225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296397428593943237960911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH5)) = N3.frac (13296397428593943237960911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296397428593943237960911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296397428593943237960911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH5)) = q11EdgeS000G028082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F01AtanDown ^ 2) 4 1 q11EdgeS000G028082F01AtanH5 q11EdgeS000G028082F01AtanH4 q11EdgeS000G028082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_db942dc106cf1ee6 : q11EdgeS000G028082F01AtanH3 = N3.frac (144670185850082641447708815087540896475409286154799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanH3_exact : hsum (-q11EdgeS000G028082F01AtanDown ^ 2) 3 3 = q11EdgeS000G028082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge8 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (-198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F01AtanH3 = N3.frac (144670185850082641447708815087540896475409286154799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db942dc106cf1ee6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F01AtanH4 = N3.frac (13296397428593943237960911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2ecaa5a59faa5b93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-198509685219742645225 : Int) * (13296397428593943237960911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2639463668106779207997621624446067218290799975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH4) = N3.frac (-2639463668106779207997621624446067218290799975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2639463668106779207997621624446067218290799975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144670185850082641447708815087540896475409286154799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH4)) = N3.frac (144670185850082641447708815087540896475409286154799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144670185850082641447708815087540896475409286154799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144670185850082641447708815087540896475409286154799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH4)) = q11EdgeS000G028082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F01AtanDown ^ 2) 3 2 q11EdgeS000G028082F01AtanH4 q11EdgeS000G028082F01AtanH3 q11EdgeS000G028082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cf3f68259d49e69f : q11EdgeS000G028082F01AtanH2 = N3.frac (1224281423726151432542716957285985902721812151863941246346110599990344580893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanH2_exact : hsum (-q11EdgeS000G028082F01AtanDown ^ 2) 2 4 = q11EdgeS000G028082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge8 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (-198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F01AtanH2 = N3.frac (1224281423726151432542716957285985902721812151863941246346110599990344580893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf3f68259d49e69f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F01AtanH3 = N3.frac (144670185850082641447708815087540896475409286154799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db942dc106cf1ee6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-198509685219742645225 : Int) * (144670185850082641447708815087540896475409286154799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-28718433053781571701642145771325749326837734172538326432499501088184775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH3) = N3.frac (-28718433053781571701642145771325749326837734172538326432499501088184775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-28718433053781571701642145771325749326837734172538326432499501088184775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224281423726151432542716957285985902721812151863941246346110599990344580893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH3)) = N3.frac (1224281423726151432542716957285985902721812151863941246346110599990344580893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224281423726151432542716957285985902721812151863941246346110599990344580893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224281423726151432542716957285985902721812151863941246346110599990344580893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH3)) = q11EdgeS000G028082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F01AtanDown ^ 2) 2 3 q11EdgeS000G028082F01AtanH3 q11EdgeS000G028082F01AtanH2 q11EdgeS000G028082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_19534c5da41a823f : q11EdgeS000G028082F01AtanH1 = N3.frac (493364398953721377696112860708360366615531497973990423123921250270943692252342603730030307719811871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanH1_exact : hsum (-q11EdgeS000G028082F01AtanDown ^ 2) 1 5 = q11EdgeS000G028082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge8 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (-198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F01AtanH1 = N3.frac (493364398953721377696112860708360366615531497973990423123921250270943692252342603730030307719811871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19534c5da41a823f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F01AtanH2 = N3.frac (1224281423726151432542716957285985902721812151863941246346110599990344580893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf3f68259d49e69f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-198509685219742645225 : Int) * (1224281423726151432542716957285985902721812151863941246346110599990344580893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-48606344008851337137153416806171857693246690396366733845361135989064402985363325273934362537185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH2) = N3.frac (-48606344008851337137153416806171857693246690396366733845361135989064402985363325273934362537185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-48606344008851337137153416806171857693246690396366733845361135989064402985363325273934362537185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493364398953721377696112860708360366615531497973990423123921250270943692252342603730030307719811871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH2)) = N3.frac (493364398953721377696112860708360366615531497973990423123921250270943692252342603730030307719811871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493364398953721377696112860708360366615531497973990423123921250270943692252342603730030307719811871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493364398953721377696112860708360366615531497973990423123921250270943692252342603730030307719811871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH2)) = q11EdgeS000G028082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F01AtanDown ^ 2) 1 4 q11EdgeS000G028082F01AtanH2 q11EdgeS000G028082F01AtanH1 q11EdgeS000G028082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6c53f224d849c629 : q11EdgeS000G028082F01AtanH0 = N3.frac (1789401227902692721873201831850490988261030583682648851742625476375486643397160071992673143579763003450721655343441116443593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanH0_exact : hsum (-q11EdgeS000G028082F01AtanDown ^ 2) 0 6 = q11EdgeS000G028082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge8 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (-198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082F01AtanH0 = N3.frac (1789401227902692721873201831850490988261030583682648851742625476375486643397160071992673143579763003450721655343441116443593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c53f224d849c629
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082F01AtanH1 = N3.frac (493364398953721377696112860708360366615531497973990423123921250270943692252342603730030307719811871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19534c5da41a823f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-198509685219742645225 : Int) * (493364398953721377696112860708360366615531497973990423123921250270943692252342603730030307719811871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-97937611534930758350154347596240649455530748003042649021457707182158660510875885671086243372513734359242833672896465975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH1) = N3.frac (-97937611534930758350154347596240649455530748003042649021457707182158660510875885671086243372513734359242833672896465975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-97937611534930758350154347596240649455530748003042649021457707182158660510875885671086243372513734359242833672896465975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789401227902692721873201831850490988261030583682648851742625476375486643397160071992673143579763003450721655343441116443593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH1)) = N3.frac (1789401227902692721873201831850490988261030583682648851742625476375486643397160071992673143579763003450721655343441116443593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789401227902692721873201831850490988261030583682648851742625476375486643397160071992673143579763003450721655343441116443593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789401227902692721873201831850490988261030583682648851742625476375486643397160071992673143579763003450721655343441116443593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082F01AtanDown ^ 2)) * q11EdgeS000G028082F01AtanH1)) = q11EdgeS000G028082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082F01AtanDown ^ 2) 0 5 q11EdgeS000G028082F01AtanH1 q11EdgeS000G028082F01AtanH0 q11EdgeS000G028082F01AtanH1_exact hBridge33
theorem q11EdgeS000G028082F01AtanP0_exact : (q11EdgeS000G028082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G028082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9578493910c722b7 : q11EdgeS000G028082F01AtanP1 = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanP1_exact : (q11EdgeS000G028082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G028082F01AtanP1 = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9578493910c722b7
  have hBridge2 : q11EdgeS000G028082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge10 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (198509685219742645225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F01AtanP0 * (q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198509685219742645225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (198509685219742645225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F01AtanP0 * (q11EdgeS000G028082F01AtanDown ^ 2)) = q11EdgeS000G028082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01AtanDown ^ 2) 0 q11EdgeS000G028082F01AtanP0 q11EdgeS000G028082F01AtanP1 q11EdgeS000G028082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b368ce16d38b11cf : q11EdgeS000G028082F01AtanP2 = N3.frac (39406095126041311617649838380480215300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanP2_exact : (q11EdgeS000G028082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G028082F01AtanP2 = N3.frac (39406095126041311617649838380480215300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b368ce16d38b11cf
  have hBridge2 : q11EdgeS000G028082F01AtanP1 = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9578493910c722b7
  have hBridge3 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge10 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198509685219742645225 : Int) * (198509685219742645225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (39406095126041311617649838380480215300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F01AtanP1 * (q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (39406095126041311617649838380480215300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39406095126041311617649838380480215300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (39406095126041311617649838380480215300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F01AtanP1 * (q11EdgeS000G028082F01AtanDown ^ 2)) = q11EdgeS000G028082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01AtanDown ^ 2) 1 q11EdgeS000G028082F01AtanP1 q11EdgeS000G028082F01AtanP2 q11EdgeS000G028082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e57e92df9eca732e : q11EdgeS000G028082F01AtanP3 = N3.frac (7822491539209695647190807454700936971579701569061856095765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanP3_exact : (q11EdgeS000G028082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G028082F01AtanP3 = N3.frac (7822491539209695647190807454700936971579701569061856095765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e57e92df9eca732e
  have hBridge2 : q11EdgeS000G028082F01AtanP2 = N3.frac (39406095126041311617649838380480215300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b368ce16d38b11cf
  have hBridge3 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge10 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39406095126041311617649838380480215300625 : Int) * (198509685219742645225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7822491539209695647190807454700936971579701569061856095765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F01AtanP2 * (q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (7822491539209695647190807454700936971579701569061856095765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7822491539209695647190807454700936971579701569061856095765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7822491539209695647190807454700936971579701569061856095765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F01AtanP2 * (q11EdgeS000G028082F01AtanDown ^ 2)) = q11EdgeS000G028082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01AtanDown ^ 2) 2 q11EdgeS000G028082F01AtanP2 q11EdgeS000G028082F01AtanP3 q11EdgeS000G028082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_04ae6262c9e1f6ab : q11EdgeS000G028082F01AtanP4 = N3.frac (1552840333082616814945838650209211137832773762289399068787499332709954359125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanP4_exact : (q11EdgeS000G028082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G028082F01AtanP4 = N3.frac (1552840333082616814945838650209211137832773762289399068787499332709954359125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04ae6262c9e1f6ab
  have hBridge2 : q11EdgeS000G028082F01AtanP3 = N3.frac (7822491539209695647190807454700936971579701569061856095765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e57e92df9eca732e
  have hBridge3 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge10 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7822491539209695647190807454700936971579701569061856095765625 : Int) * (198509685219742645225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1552840333082616814945838650209211137832773762289399068787499332709954359125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F01AtanP3 * (q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (1552840333082616814945838650209211137832773762289399068787499332709954359125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1552840333082616814945838650209211137832773762289399068787499332709954359125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1552840333082616814945838650209211137832773762289399068787499332709954359125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F01AtanP3 * (q11EdgeS000G028082F01AtanDown ^ 2)) = q11EdgeS000G028082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01AtanDown ^ 2) 3 q11EdgeS000G028082F01AtanP3 q11EdgeS000G028082F01AtanP4 q11EdgeS000G028082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b2979b3f0721a9a9 : q11EdgeS000G028082F01AtanP5 = N3.frac (308253845716750585314246019895118587172691057316239268208747727824980072976965907033936078398916015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanP5_exact : (q11EdgeS000G028082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G028082F01AtanP5 = N3.frac (308253845716750585314246019895118587172691057316239268208747727824980072976965907033936078398916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2979b3f0721a9a9
  have hBridge2 : q11EdgeS000G028082F01AtanP4 = N3.frac (1552840333082616814945838650209211137832773762289399068787499332709954359125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_04ae6262c9e1f6ab
  have hBridge3 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge10 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1552840333082616814945838650209211137832773762289399068787499332709954359125390625 : Int) * (198509685219742645225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (308253845716750585314246019895118587172691057316239268208747727824980072976965907033936078398916015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F01AtanP4 * (q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (308253845716750585314246019895118587172691057316239268208747727824980072976965907033936078398916015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (308253845716750585314246019895118587172691057316239268208747727824980072976965907033936078398916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (308253845716750585314246019895118587172691057316239268208747727824980072976965907033936078398916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F01AtanP4 * (q11EdgeS000G028082F01AtanDown ^ 2)) = q11EdgeS000G028082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01AtanDown ^ 2) 4 q11EdgeS000G028082F01AtanP4 q11EdgeS000G028082F01AtanP5 q11EdgeS000G028082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a222872f41b0e5b3 : q11EdgeS000G028082F01AtanP6 = N3.frac (61191373881007273372874413130403182065477277800555489333121531840211002614903971529917964139382670314114616171054931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanP6_exact : (q11EdgeS000G028082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G028082F01AtanP6 = N3.frac (61191373881007273372874413130403182065477277800555489333121531840211002614903971529917964139382670314114616171054931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a222872f41b0e5b3
  have hBridge2 : q11EdgeS000G028082F01AtanP5 = N3.frac (308253845716750585314246019895118587172691057316239268208747727824980072976965907033936078398916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2979b3f0721a9a9
  have hBridge3 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14089346515 : Int) * (14089346515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (198509685219742645225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082F01AtanDown ^ 2) = (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanDown) := pow_two q11EdgeS000G028082F01AtanDown
  have hBridge10 : (q11EdgeS000G028082F01AtanDown ^ 2) = N3.frac (198509685219742645225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (308253845716750585314246019895118587172691057316239268208747727824980072976965907033936078398916015625 : Int) * (198509685219742645225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (61191373881007273372874413130403182065477277800555489333121531840211002614903971529917964139382670314114616171054931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082F01AtanP5 * (q11EdgeS000G028082F01AtanDown ^ 2)) = N3.frac (61191373881007273372874413130403182065477277800555489333121531840211002614903971529917964139382670314114616171054931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61191373881007273372874413130403182065477277800555489333121531840211002614903971529917964139382670314114616171054931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (61191373881007273372874413130403182065477277800555489333121531840211002614903971529917964139382670314114616171054931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082F01AtanP5 * (q11EdgeS000G028082F01AtanDown ^ 2)) = q11EdgeS000G028082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082F01AtanDown ^ 2) 5 q11EdgeS000G028082F01AtanP5 q11EdgeS000G028082F01AtanP6 q11EdgeS000G028082F01AtanP5_exact hBridge19
def q11EdgeS000G028082F01AtanSeries : QI := ⟨((396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385 : Rat) / (9009 * 2 ^ 520)), ((396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G028082F01AtanShifted : QI := ⟨((396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385 : Rat) / (9009 * 2 ^ 520)), ((396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G028082F01AtanPositive : QI := ⟨((4594487660083304609842916906848850242330067137388671221960969131902821278199528898958605206449169166943461287342411417436447969971276512808131060852029145332115048063860843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4594487660085986707549178577366563441546474252472339504004886833579902276370365640891281183110164340784318488020425493614249335179681561702693070331524342678287638181523905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G028082F01AtanValue : QI := ⟨((1713020250759 : Rat) / 1099511627776), ((1713020250761 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bbc072fe893ddf6d : q11EdgeS000G028082F01AtanSeries.lo = N3.frac (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d460652560c8c1a : q11EdgeS000G028082F01AtanSeries.hi = N3.frac (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanSeries_exact : atser q11EdgeS000G028082F01AtanRatio = q11EdgeS000G028082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082F01AtanRatio q11EdgeS000G028082F01AtanDown q11EdgeS000G028082F01AtanUp q11EdgeS000G028082F01AtanH0 q11EdgeS000G028082F01AtanP6 q11EdgeS000G028082F01AtanSeries
    q11EdgeS000G028082F01AtanDown_exact q11EdgeS000G028082F01AtanUp_exact q11EdgeS000G028082F01AtanH0_exact q11EdgeS000G028082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F01AtanDown = N3.frac (14089346515) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082F01AtanUp = N3.frac (3522336629) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G028082F01AtanH0 = N3.frac (1789401227902692721873201831850490988261030583682648851742625476375486643397160071992673143579763003450721655343441116443593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c53f224d849c629
  have hBridge7 : q11EdgeS000G028082F01AtanP6 = N3.frac (61191373881007273372874413130403182065477277800555489333121531840211002614903971529917964139382670314114616171054931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a222872f41b0e5b3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14089346515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14089346515 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (14089346515 : Int) * (1789401227902692721873201831850490988261030583682648851742625476375486643397160071992673143579763003450721655343441116443593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (25211493954287524460040060501474331206494457164517544465268711932521177570576825021227118461029628497194358128948143222072246228628395 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanH0) = N3.frac (25211493954287524460040060501474331206494457164517544465268711932521177570576825021227118461029628497194358128948143222072246228628395) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14089346515 : Int) * (61191373881007273372874413130403182065477277800555489333121531840211002614903971529917964139382670314114616171054931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (862146470338431851785760408171516313779142785790943348699735528704338426556953158334708886283106200241564722660215444984403076171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanP6) = N3.frac (862146470338431851785760408171516313779142785790943348699735528704338426556953158334708886283106200241564722660215444984403076171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (862146470338431851785760408171516313779142785790943348699735528704338426556953158334708886283106200241564722660215444984403076171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (862146470338431851785760408171516313779142785790943348699735528704338426556953158334708886283106200241564722660215444984403076171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanP6) / (13 : Rat)) = N3.frac (862146470338431851785760408171516313779142785790943348699735528704338426556953158334708886283106200241564722660215444984403076171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((25211493954287524460040060501474331206494457164517544465268711932521177570576825021227118461029628497194358128948143222072246228628395 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (862146470338431851785760408171516313779142785790943348699735528704338426556953158334708886283106200241564722660215444984403076171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanH0) - ((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanP6) / (13 : Rat))) = N3.frac (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((25211493954287524460040060501474331206494457164517544465268711932521177570576825021227118461029628497194358128948143222072246228628395 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (862146470338431851785760408171516313779142785790943348699735528704338426556953158334708886283106200241564722660215444984403076171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (396224737901152079290409944693259378288342462809845371670758072306715018989998318632231782382610237293419651463306787327719601788130585591315428810398788187135 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanH0) + ((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanP6) / (13 : Rat))) = N3.frac (396224737901152079290409944693259378288342462809845371670758072306715018989998318632231782382610237293419651463306787327719601788130585591315428810398788187135) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3522336629 : Int) * 1099511627776 - (14089346515 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G028082F01AtanUp - q11EdgeS000G028082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((396224737901152079290409944693259378288342462809845371670758072306715018989998318632231782382610237293419651463306787327719601788130585591315428810398788187135 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanH0) + ((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G028082F01AtanUp - q11EdgeS000G028082F01AtanDown)) = N3.frac (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082F01AtanSeries.lo = N3.frac (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbc072fe893ddf6d
  have hBridge52 : q11EdgeS000G028082F01AtanSeries.hi = N3.frac (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d460652560c8c1a
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanH0) - ((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanP6) / (13 : Rat))) = q11EdgeS000G028082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanH0) + ((q11EdgeS000G028082F01AtanDown * q11EdgeS000G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G028082F01AtanUp - q11EdgeS000G028082F01AtanDown)) = q11EdgeS000G028082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_176ecb9c89e751dc : q11EdgeS000G028082F01AtanShifted.lo = N3.frac (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9201cf6782707aa : q11EdgeS000G028082F01AtanShifted.hi = N3.frac (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanShifted_exact : atanS q11EdgeS000G028082F01AtanReduced = q11EdgeS000G028082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082F01AtanReduced q11EdgeS000G028082F01AtanRatio q11EdgeS000G028082F01AtanIndex q11EdgeS000G028082F01AtanSeries q11EdgeS000G028082F01AtanShifted
    q11EdgeS000G028082F01AtanIndex_exact q11EdgeS000G028082F01AtanRatio_exact q11EdgeS000G028082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F01AtanSeries.lo = N3.frac (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbc072fe893ddf6d
  have hBridge5 : q11EdgeS000G028082F01AtanSeries.hi = N3.frac (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d460652560c8c1a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082F01AtanSeries.lo) = N3.frac (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082F01AtanSeries.hi) = N3.frac (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082F01AtanShifted.lo = N3.frac (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_176ecb9c89e751dc
  have hBridge17 : q11EdgeS000G028082F01AtanShifted.hi = N3.frac (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9201cf6782707aa
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082F01AtanSeries.lo) = q11EdgeS000G028082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082F01AtanSeries.hi) = q11EdgeS000G028082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cf4c0a1ae3d89c5a : q11EdgeS000G028082F01AtanPositive.lo = N3.frac (4594487660083304609842916906848850242330067137388671221960969131902821278199528898958605206449169166943461287342411417436447969971276512808131060852029145332115048063860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8012d230305264e : q11EdgeS000G028082F01AtanPositive.hi = N3.frac (4594487660085986707549178577366563441546474252472339504004886833579902276370365640891281183110164340784318488020425493614249335179681561702693070331524342678287638181523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082F01AtanPositive_exact : atanP q11EdgeS000G028082F01AtanMagnitude = q11EdgeS000G028082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082F01AtanMagnitude q11EdgeS000G028082F01AtanReduced q11EdgeS000G028082F01AtanShifted q11EdgeS000G028082F01AtanPositive
    q11EdgeS000G028082F01AtanReduced_exact q11EdgeS000G028082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F01AtanMagnitude = N3.frac (19535225873824481278069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (1 : Int) * 250328018050000000000 < (19535225873824481278069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19284897855774481278068 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082F01AtanShifted.lo = N3.frac (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_176ecb9c89e751dc
  have hBridge24 : q11EdgeS000G028082F01AtanShifted.hi = N3.frac (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9201cf6782707aa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (396224737929275911980206718705776187731549098058334492338026797404805164039263292627259050854274074975918650631485668150192354053795676404210136972723156382719 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4594487660083304609842916906848850242330067137388671221960969131902821278199528898958605206449169166943461287342411417436447969971276512808131060852029145332115048063860843057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082F01AtanShifted.hi) = N3.frac (4594487660083304609842916906848850242330067137388671221960969131902821278199528898958605206449169166943461287342411417436447969971276512808131060852029145332115048063860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (396224737901152079290408749758251489221795887745919645949147174414813912742517020798788998169551029356342199556790398942526066979424978532708680427735213968385 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4594487660085986707549178577366563441546474252472339504004886833579902276370365640891281183110164340784318488020425493614249335179681561702693070331524342678287638181523905999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082F01AtanShifted.lo) = N3.frac (4594487660085986707549178577366563441546474252472339504004886833579902276370365640891281183110164340784318488020425493614249335179681561702693070331524342678287638181523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082F01AtanPositive.lo = N3.frac (4594487660083304609842916906848850242330067137388671221960969131902821278199528898958605206449169166943461287342411417436447969971276512808131060852029145332115048063860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf4c0a1ae3d89c5a
  have hBridge46 : q11EdgeS000G028082F01AtanPositive.hi = N3.frac (4594487660085986707549178577366563441546474252472339504004886833579902276370365640891281183110164340784318488020425493614249335179681561702693070331524342678287638181523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8012d230305264e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4594487660083304609842916906848850242330067137388671221960969131902821278199528898958605206449169166943461287342411417436447969971276512808131060852029145332115048063860843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4594487660083304609842916906848850242330067137388671221960969131902821278199528898958605206449169166943461287342411417436447969971276512808131060852029145332115048063860843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082F01AtanShifted.hi) = q11EdgeS000G028082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4594487660085986707549178577366563441546474252472339504004886833579902276370365640891281183110164340784318488020425493614249335179681561702693070331524342678287638181523905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4594487660085986707549178577366563441546474252472339504004886833579902276370365640891281183110164340784318488020425493614249335179681561702693070331524342678287638181523905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082F01AtanShifted.lo) = q11EdgeS000G028082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082F01AtanValue_exact : atanI q11EdgeS000G028082F01AtanArgument = q11EdgeS000G028082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082F01AtanArgument q11EdgeS000G028082F01AtanMagnitude q11EdgeS000G028082F01AtanPositive q11EdgeS000G028082F01AtanValue
    q11EdgeS000G028082F01AtanMagnitude_exact q11EdgeS000G028082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F01AtanArgument = N3.frac (19535225873824481278069) (250328018050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (250328018050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250328018049999999999 rfl
  have hInt7 : (0 : Int) * 250328018050000000000 ≤ (19535225873824481278069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19535225873824481278069 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082F01AtanPositive.lo = N3.frac (4594487660083304609842916906848850242330067137388671221960969131902821278199528898958605206449169166943461287342411417436447969971276512808131060852029145332115048063860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf4c0a1ae3d89c5a
  have hBridge10 : q11EdgeS000G028082F01AtanPositive.hi = N3.frac (4594487660085986707549178577366563441546474252472339504004886833579902276370365640891281183110164340784318488020425493614249335179681561702693070331524342678287638181523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8012d230305264e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713020250759 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4594487660083304609842916906848850242330067137388671221960969131902821278199528898958605206449169166943461287342411417436447969971276512808131060852029145332115048063860843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1602314938421332468558770690635126560947152483341779889056286978475734196214270971056604119433193820867914201710923915052951016987696294183577270031240280000112748749737951232 rfl
  have hInt13 : (4594487660083304609842916906848850242330067137388671221960969131902821278199528898958605206449169166943461287342411417436447969971276512808131060852029145332115048063860843057 : Int) * 1099511627776 < ((1713020250759 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1346682660232301742136111907236857515284820335938417179789210215042072740966700335437733906743213234309319612019594952919252809434491856418166400474028558399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G028082F01AtanPositive.lo) = N3.frac (1713020250759) 1099511627776 := root129_rdn_cert (1713020250759 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713020250761 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4594487660085986707549178577366563441546474252472339504004886833579902276370365640891281183110164340784318488020425493614249335179681561702693070331524342678287638181523905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1602314954633743516591716404315497276667454887391007311358883195973511913378298966663655011097781458344628141275648504169235977362252580951140528390551365305878453218101428223 rfl
  have hInt17 : (4594487660085986707549178577366563441546474252472339504004886833579902276370365640891281183110164340784318488020425493614249335179681561702693070331524342678287638181523905999 : Int) * 1099511627776 ≤ (1713020250761 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1346682644019890694103166193556486799564517931889189757486613997544295023802672339830683015078625596832605672454870363802967849059935569650603142114717473094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G028082F01AtanPositive.hi) = N3.frac (1713020250761) 1099511627776 := root129_rup_cert (1713020250761 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082F01AtanValue.lo = N3.frac (1713020250759) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G028082F01AtanValue.hi = N3.frac (1713020250761) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713020250759 : Int) * 1099511627776 = (1713020250759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082F01AtanPositive.lo) = q11EdgeS000G028082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713020250761 : Int) * 1099511627776 = (1713020250761 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082F01AtanPositive.hi) = q11EdgeS000G028082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082F01 : EV := ⟨⟨((1641729859021 : Rat) / 1099511627776), ((820864929513 : Rat) / 549755813888)⟩, ⟨((1497958819289 : Rat) / 1099511627776), ((748979409645 : Rat) / 549755813888)⟩, ⟨((1713020250759 : Rat) / 1099511627776), ((1713020250761 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G028082F01AtU_exact : edge q11EdgeS000G028082F01U q11EdgeS000G028082Y = q11EdgeS000G028082F01 := by
  refine q11Edge082_exact q11EdgeS000G028082F01U q11EdgeS000G028082Y q11EdgeS000G028082F01LogArgument q11EdgeS000G028082F01AtanArgument q11EdgeS000G028082F01LogValue q11EdgeS000G028082F01AtanValue q11EdgeS000G028082F01
    q11EdgeS000G028082F01LogArgument_exact q11EdgeS000G028082F01AtanArgument_exact q11EdgeS000G028082F01LogValue_exact q11EdgeS000G028082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082F01U = N3.frac (19535225873824481278069) (5002389890224093405000) := rfl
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
  have hInt18 : (0 : Int) * 5002389890224093405000 ≤ (19535225873824481278069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19535225873824481278069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082F01LogValue.lo = N3.frac (1497958819289) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G028082F01LogValue.hi = N3.frac (748979409645) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497958819289 : Int) * (1099511627776 : Int) = (1497958819289 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.lo) = N3.frac (1497958819289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748979409645 : Int) * (549755813888 : Int) = (748979409645 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.hi) = N3.frac (748979409645) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082F01AtanValue.lo = N3.frac (1713020250759) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G028082F01AtanValue.hi = N3.frac (1713020250761) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497958819289 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398447191513 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.lo) - (1 : Rat)) = N3.frac (398447191513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19535225873824481278069 : Int) * (398447191513 : Int) * (5500185850970498889145416417280000 : Int) = (7783755884997455865550641849828397 : Int) * 5002389890224093405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.lo) - (1 : Rat))) = N3.frac (7783755884997455865550641849828397) (5500185850970498889145416417280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (1713020250759 : Int) * (8594040392141404514289713152 : Int) = (670026506643772622187421875 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082F01AtanValue.lo) = N3.frac (670026506643772622187421875) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500185850970498889145416417280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7783755884997455865550641849828397 : Int) * 8594040392141404514289713152 + (670026506643772622187421875 : Int) * 5500185850970498889145416417280000) * (5500185850970498889145416417280000 : Int) = (8212572849249470343750591849828397 : Int) * 5500185850970498889145416417280000 * 8594040392141404514289713152 := rfl
  have hBridge57 : ((q11EdgeS000G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F01AtanValue.lo)) = N3.frac (8212572849249470343750591849828397) (5500185850970498889145416417280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748979409645 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (199223595757 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.hi) - (1 : Rat)) = N3.frac (199223595757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750092925485249444572708208640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19535225873824481278069 : Int) * (199223595757 : Int) * (2750092925485249444572708208640000 : Int) = (3891877942508495545712233165553233 : Int) * 5002389890224093405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.hi) - (1 : Rat))) = N3.frac (3891877942508495545712233165553233) (2750092925485249444572708208640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (1713020250761 : Int) * (8594040392141404514289713152 : Int) = (670026506644554897243828125 : Int) * 1000477978044818681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082F01AtanValue.hi) = N3.frac (670026506644554897243828125) (8594040392141404514289713152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750092925485249444572708208640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594040392141404514289713152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750092925485249444572708208640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3891877942508495545712233165553233 : Int) * 8594040392141404514289713152 + (670026506644554897243828125 : Int) * 2750092925485249444572708208640000) * (2750092925485249444572708208640000 : Int) = (4106286424634753112830258165553233 : Int) * 2750092925485249444572708208640000 * 8594040392141404514289713152 := rfl
  have hBridge77 : ((q11EdgeS000G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F01AtanValue.hi)) = N3.frac (4106286424634753112830258165553233) (2750092925485249444572708208640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500185850970498889145416417280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1641729859021 : Int) * 5500185850970498889145416417280000 ≤ (8212572849249470343750591849828397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171340256309911858786423455875072 rfl
  have hInt80 : (8212572849249470343750591849828397 : Int) * 1099511627776 < ((1641729859021 : Int)+1) * 5500185850970498889145416417280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1328845594660587030358992961404927 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F01AtanValue.lo))) = N3.frac (1641729859021) 1099511627776 := root129_rdn_cert (1641729859021 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750092925485249444572708208640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1641729859026 : Int)-1) * 2750092925485249444572708208640000 < (4106286424634753112830258165553233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2100140992568347260743420433399807 rfl
  have hInt84 : (4106286424634753112830258165553233 : Int) * 1099511627776 ≤ (1641729859026 : Int) * 2750092925485249444572708208640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 649951932916902183829287775240192 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F01AtanValue.hi))) = N3.frac (1641729859026) 1099511627776 := root129_rup_cert (1641729859026 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082F01.g.lo = N3.frac (1641729859021) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1641729859021 : Int) * 1099511627776 = (1641729859021 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F01AtanValue.lo))) = q11EdgeS000G028082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082F01.g.hi = N3.frac (820864929513) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1641729859026 : Int) * 549755813888 = (820864929513 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082F01AtanValue.hi))) = q11EdgeS000G028082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082F01.l.lo = N3.frac (1497958819289) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497958819289 : Int) * 1099511627776 = (1497958819289 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.lo) = q11EdgeS000G028082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082F01.l.hi = N3.frac (748979409645) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748979409645 : Int) * 549755813888 = (748979409645 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082F01LogValue.hi) = q11EdgeS000G028082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082F01.a.lo = N3.frac (1713020250759) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1713020250759 : Int) * 1099511627776 = (1713020250759 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G028082F01AtanValue.lo = q11EdgeS000G028082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082F01.a.hi = N3.frac (1713020250761) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1713020250761 : Int) * 1099511627776 = (1713020250761 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G028082F01AtanValue.hi = q11EdgeS000G028082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082F01_exact : edge (q11EdgeS000G028082X + frequencyEdge 1) q11EdgeS000G028082Y = q11EdgeS000G028082F01 := by
  rw [q11EdgeS000G028082F01U_exact]
  exact q11EdgeS000G028082F01AtU_exact

end Li2Lean.P0.Q11Data
end
