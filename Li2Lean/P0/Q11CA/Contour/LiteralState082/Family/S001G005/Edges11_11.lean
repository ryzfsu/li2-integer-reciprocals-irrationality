/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G005.Coordinates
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
def q11EdgeS001G005082F02U : Rat := ((24546320436570751641581 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082F02LogArgument : Rat := ((602681643130697986879888752734999406288179561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082F02AtanArgument : Rat := ((24546320436570751641581 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082F02U_exact : q11EdgeS001G005082X + frequencyEdge 2 = q11EdgeS001G005082F02U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 2 + (5 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (24546320436570751641581 : Int) * 5006094321461720845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G005082X + frequencyEdge 2) = N3.frac (24546320436570751641581) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082F02U = N3.frac (24546320436570751641581) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24546320436570751641581 : Int) * 5006094321461720845000 = (24546320436570751641581 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X + frequencyEdge 2) = q11EdgeS001G005082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082F02LogArgument_exact : q11EdgeS001G005082F02U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082F02LogArgument := by
  have hBridge1 : q11EdgeS001G005082F02U = N3.frac (24546320436570751641581) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24546320436570751641581 : Int) * (24546320436570751641581 : Int) * (25060980355371287241296828628707514025000000 : Int) = (602521846974810935463566252734999406288179561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082F02U * q11EdgeS001G005082F02U) = N3.frac (602521846974810935463566252734999406288179561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02U ^ 2) = (q11EdgeS001G005082F02U * q11EdgeS001G005082F02U) := pow_two q11EdgeS001G005082F02U
  have hBridge8 : (q11EdgeS001G005082F02U ^ 2) = N3.frac (602521846974810935463566252734999406288179561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((602521846974810935463566252734999406288179561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (602681643130697986879888752734999406288179561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082F02U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (602681643130697986879888752734999406288179561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082F02LogArgument = N3.frac (602681643130697986879888752734999406288179561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602681643130697986879888752734999406288179561 : Int) * 25060980355371287241296828628707514025000000 = (602681643130697986879888752734999406288179561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082F02U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082F02AtanArgument_exact : q11EdgeS001G005082F02U / q11EdgeS001G005082Y = q11EdgeS001G005082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G005082F02U = N3.frac (24546320436570751641581) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24546320436570751641581 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (24546320436570751641581 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082F02U / q11EdgeS001G005082Y) = N3.frac (24546320436570751641581) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082F02AtanArgument = N3.frac (24546320436570751641581) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24546320436570751641581 : Int) * 399745113650000000000 = (24546320436570751641581 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082F02U / q11EdgeS001G005082Y) = q11EdgeS001G005082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082F02LogK : Int := 5
def q11EdgeS001G005082F02LogDown : Rat := ((206575952771 : Rat) / 274877906944)
def q11EdgeS001G005082F02LogUp : Rat := ((826303811085 : Rat) / 1099511627776)
def q11EdgeS001G005082F02LogY : Rat := ((-68301954173 : Rat) / 481453859715)
theorem q11EdgeS001G005082F02LogK_exact : logRed q11EdgeS001G005082F02LogArgument = q11EdgeS001G005082F02LogK := by
  have hBridge1 : q11EdgeS001G005082F02LogArgument = N3.frac (602681643130697986879888752734999406288179561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8525246714418598911995010466559484524158041 : Int) * 602681643130697986879888752734999406288179561 + (-205020299488769306920476507114252407117820806 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082F02LogArgument.num = (602681643130697986879888752734999406288179561 : Int) ∧ q11EdgeS001G005082F02LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (8525246714418598911995010466559484524158041) (-205020299488769306920476507114252407117820806) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602681643130697986879888752734999406288179561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602681643130697986879888752734999406288179561 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602681643130697986879888752734999406288179561 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400975685685940595860749258059320224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602681643130697986879888752734999406288179561 : Int) * 1 * (400975685685940595860749258059320224400000000 : Int) = (602681643130697986879888752734999406288179561 : Int) * 25060980355371287241296828628707514025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082F02LogArgument / pow2z (4 : Int)) = N3.frac (602681643130697986879888752734999406288179561) (400975685685940595860749258059320224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400975685685940595860749258059320224400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400975685685940595860749258059320224399999999 rfl
  have hInt41 : (4 : Int) * 400975685685940595860749258059320224400000000 < (602681643130697986879888752734999406288179561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204142186648331577196669225967717321264538682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G005082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G005082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602681643130697986879888752734999406288179561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G005082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G005082F02LogDown_exact : rdn (q11EdgeS001G005082F02LogArgument / pow2z q11EdgeS001G005082F02LogK) = q11EdgeS001G005082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G005082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F02LogArgument = N3.frac (602681643130697986879888752734999406288179561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801951371371881191721498516118640448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602681643130697986879888752734999406288179561 : Int) * 1 * (801951371371881191721498516118640448800000000 : Int) = (602681643130697986879888752734999406288179561 : Int) * 25060980355371287241296828628707514025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F02LogArgument / pow2z q11EdgeS001G005082F02LogK) = N3.frac (602681643130697986879888752734999406288179561) (801951371371881191721498516118640448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (801951371371881191721498516118640448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826303811084 : Int) * 801951371371881191721498516118640448800000000 ≤ (602681643130697986879888752734999406288179561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 722430115418879313170162838153704763683086336 rfl
  have hInt18 : (602681643130697986879888752734999406288179561 : Int) * 1099511627776 < ((826303811084 : Int)+1) * 801951371371881191721498516118640448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79521255953001878551335677964935685116913663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082F02LogArgument / pow2z q11EdgeS001G005082F02LogK)) = N3.frac (826303811084) 1099511627776 := root129_rdn_cert (826303811084 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082F02LogDown = N3.frac (206575952771) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826303811084 : Int) * 274877906944 = (206575952771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082F02LogArgument / pow2z q11EdgeS001G005082F02LogK)) = q11EdgeS001G005082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082F02LogUp_exact : rup (q11EdgeS001G005082F02LogArgument / pow2z q11EdgeS001G005082F02LogK) = q11EdgeS001G005082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G005082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G005082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F02LogArgument = N3.frac (602681643130697986879888752734999406288179561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801951371371881191721498516118640448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602681643130697986879888752734999406288179561 : Int) * 1 * (801951371371881191721498516118640448800000000 : Int) = (602681643130697986879888752734999406288179561 : Int) * 25060980355371287241296828628707514025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F02LogArgument / pow2z q11EdgeS001G005082F02LogK) = N3.frac (602681643130697986879888752734999406288179561) (801951371371881191721498516118640448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (801951371371881191721498516118640448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826303811085 : Int)-1) * 801951371371881191721498516118640448800000000 < (602681643130697986879888752734999406288179561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 722430115418879313170162838153704763683086335 rfl
  have hInt18 : (602681643130697986879888752734999406288179561 : Int) * 1099511627776 ≤ (826303811085 : Int) * 801951371371881191721498516118640448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79521255953001878551335677964935685116913664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082F02LogArgument / pow2z q11EdgeS001G005082F02LogK)) = N3.frac (826303811085) 1099511627776 := root129_rup_cert (826303811085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082F02LogUp = N3.frac (826303811085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826303811085 : Int) * 1099511627776 = (826303811085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082F02LogArgument / pow2z q11EdgeS001G005082F02LogK)) = q11EdgeS001G005082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082F02LogY_exact : logCoordinate q11EdgeS001G005082F02LogDown = q11EdgeS001G005082F02LogY := by
  have hBridge1 : q11EdgeS001G005082F02LogDown = N3.frac (206575952771) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206575952771 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68301954173 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082F02LogDown - (1 : Rat)) = N3.frac (-68301954173) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206575952771 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481453859715 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082F02LogDown + (1 : Rat)) = N3.frac (481453859715) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68301954173 : Int) * 274877906944 * (481453859715 : Int) = (-68301954173 : Int) * 274877906944 * (481453859715 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082F02LogDown - (1 : Rat)) / (q11EdgeS001G005082F02LogDown + (1 : Rat))) = N3.frac (-68301954173) (481453859715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082F02LogDown = ((q11EdgeS001G005082F02LogDown - (1 : Rat)) / (q11EdgeS001G005082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082F02LogDown = N3.frac (-68301954173) (481453859715) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt23 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68301954173 : Int) * 481453859715 = (-68301954173 : Int) * 481453859715 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082F02LogDown = q11EdgeS001G005082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082F02LogH0 : Rat := ((17292407384242707622579408304769001036115007360756662248949410230519777920383371297237755071390902435698058541017731156 : Rat) / 17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375)
def q11EdgeS001G005082F02LogH1 : Rat := ((25001969200085266516952994288491006262637372811568241415235387393906962874053619565414261749989 : Rat) / 74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375)
def q11EdgeS001G005082F02LogH2 : Rat := ((64867066380946850566216049669453668144202435316329242287970683018106016 : Rat) / 319666780185596670699808415808414684799410234068254290648987857240484375)
def q11EdgeS001G005082F02LogH3 : Rat := ((200145537452559441248177988915284471365165978829 : Rat) / 1379075875334524542150844356569400234790425849375)
def q11EdgeS001G005082F02LogH4 : Rat := ((95991200810142045471068 : Rat) / 849925336459726632897825)
def q11EdgeS001G005082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082F02LogP1 : Rat := ((4665156943850592113929 : Rat) / 231797819034470899881225)
def q11EdgeS001G005082F02LogP2 : Rat := ((21763689310757396661637349662372204915817041 : Rat) / 53730228909137319824058871035171437719107500625)
def q11EdgeS001G005082F02LogP3 : Rat := ((101531026311886776122373618552029278400940707547023245392391664089 : Rat) / 12454549877360909248044483732795377329847151976685232103207319113265625)
def q11EdgeS001G005082F02LogP4 : Rat := ((473658172415175767357186597590463532668740155532084609479320197569738654577580585995681 : Rat) / 2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625)
def q11EdgeS001G005082F02LogP5 : Rat := ((2209689712054238215806102928092142081672459889707093214967138326373699409958788733496968388335599875053940649 : Rat) / 669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625)
def q11EdgeS001G005082F02LogP6 : Rat := ((10308549303945044848347151213847936766442001118499656373519555486468414826262206717888424849892838925125089801800715656534612199921 : Rat) / 155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625)
theorem q11EdgeS001G005082F02LogH6_exact : hsum (q11EdgeS001G005082F02LogY ^ 2) 6 0 = q11EdgeS001G005082F02LogH6 := by
  have hBridge1 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt2 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge6 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge8 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082F02LogH5_exact : hsum (q11EdgeS001G005082F02LogY ^ 2) 5 1 = q11EdgeS001G005082F02LogH5 := by
  have hBridge1 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt2 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge6 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge8 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4665156943850592113929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231797819034470899881225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH6)) = q11EdgeS001G005082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 5 0 q11EdgeS001G005082F02LogH6 q11EdgeS001G005082F02LogH5 q11EdgeS001G005082F02LogH6_exact hBridge32
theorem q11EdgeS001G005082F02LogH4_exact : hsum (q11EdgeS001G005082F02LogY ^ 2) 4 2 = q11EdgeS001G005082F02LogH4 := by
  have hBridge1 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt2 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge6 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge8 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F02LogH4 = N3.frac (95991200810142045471068) (849925336459726632897825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2549776009379179898693475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4665156943850592113929 : Int) * (1 : Int) * (2549776009379179898693475 : Int) = (4665156943850592113929 : Int) * 231797819034470899881225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH5) = N3.frac (4665156943850592113929) (2549776009379179898693475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2549776009379179898693475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (849925336459726632897825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2549776009379179898693475 + (4665156943850592113929 : Int) * 9) * (849925336459726632897825 : Int) = (95991200810142045471068 : Int) * 9 * 2549776009379179898693475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH5)) = N3.frac (95991200810142045471068) (849925336459726632897825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (849925336459726632897825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (849925336459726632897825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95991200810142045471068 : Int) * 849925336459726632897825 = (95991200810142045471068 : Int) * 849925336459726632897825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH5)) = q11EdgeS001G005082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 4 1 q11EdgeS001G005082F02LogH5 q11EdgeS001G005082F02LogH4 q11EdgeS001G005082F02LogH5_exact hBridge32
theorem q11EdgeS001G005082F02LogH3_exact : hsum (q11EdgeS001G005082F02LogY ^ 2) 3 3 = q11EdgeS001G005082F02LogH3 := by
  have hBridge1 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt2 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge6 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge8 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F02LogH3 = N3.frac (200145537452559441248177988915284471365165978829) (1379075875334524542150844356569400234790425849375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F02LogH4 = N3.frac (95991200810142045471068) (849925336459726632897825) := rfl
  have hInt19 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (849925336459726632897825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197010839333503506021549193795628604970060835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4665156943850592113929 : Int) * (95991200810142045471068 : Int) * (197010839333503506021549193795628604970060835625 : Int) = (447814017007990746661256445665123770729306172 : Int) * 231797819034470899881225 * 849925336459726632897825 := rfl
  have hBridge23 : ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH4) = N3.frac (447814017007990746661256445665123770729306172) (197010839333503506021549193795628604970060835625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197010839333503506021549193795628604970060835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1379075875334524542150844356569400234790425849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197010839333503506021549193795628604970060835625 + (447814017007990746661256445665123770729306172 : Int) * 7) * (1379075875334524542150844356569400234790425849375 : Int) = (200145537452559441248177988915284471365165978829 : Int) * 7 * 197010839333503506021549193795628604970060835625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH4)) = N3.frac (200145537452559441248177988915284471365165978829) (1379075875334524542150844356569400234790425849375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1379075875334524542150844356569400234790425849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1379075875334524542150844356569400234790425849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200145537452559441248177988915284471365165978829 : Int) * 1379075875334524542150844356569400234790425849375 = (200145537452559441248177988915284471365165978829 : Int) * 1379075875334524542150844356569400234790425849375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH4)) = q11EdgeS001G005082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 3 2 q11EdgeS001G005082F02LogH4 q11EdgeS001G005082F02LogH3 q11EdgeS001G005082F02LogH4_exact hBridge32
theorem q11EdgeS001G005082F02LogH2_exact : hsum (q11EdgeS001G005082F02LogY ^ 2) 2 4 = q11EdgeS001G005082F02LogH2 := by
  have hBridge1 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt2 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge6 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge8 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F02LogH2 = N3.frac (64867066380946850566216049669453668144202435316329242287970683018106016) (319666780185596670699808415808414684799410234068254290648987857240484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F02LogH3 = N3.frac (200145537452559441248177988915284471365165978829) (1379075875334524542150844356569400234790425849375) := rfl
  have hInt19 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1379075875334524542150844356569400234790425849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (319666780185596670699808415808414684799410234068254290648987857240484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4665156943850592113929 : Int) * (200145537452559441248177988915284471365165978829 : Int) * (319666780185596670699808415808414684799410234068254290648987857240484375 : Int) = (933710343827516426254366507770731184320388502678384158173111570009141 : Int) * 231797819034470899881225 * 1379075875334524542150844356569400234790425849375 := rfl
  have hBridge23 : ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH3) = N3.frac (933710343827516426254366507770731184320388502678384158173111570009141) (319666780185596670699808415808414684799410234068254290648987857240484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319666780185596670699808415808414684799410234068254290648987857240484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (319666780185596670699808415808414684799410234068254290648987857240484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 319666780185596670699808415808414684799410234068254290648987857240484375 + (933710343827516426254366507770731184320388502678384158173111570009141 : Int) * 5) * (319666780185596670699808415808414684799410234068254290648987857240484375 : Int) = (64867066380946850566216049669453668144202435316329242287970683018106016 : Int) * 5 * 319666780185596670699808415808414684799410234068254290648987857240484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH3)) = N3.frac (64867066380946850566216049669453668144202435316329242287970683018106016) (319666780185596670699808415808414684799410234068254290648987857240484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (319666780185596670699808415808414684799410234068254290648987857240484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (319666780185596670699808415808414684799410234068254290648987857240484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64867066380946850566216049669453668144202435316329242287970683018106016 : Int) * 319666780185596670699808415808414684799410234068254290648987857240484375 = (64867066380946850566216049669453668144202435316329242287970683018106016 : Int) * 319666780185596670699808415808414684799410234068254290648987857240484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH3)) = q11EdgeS001G005082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 2 3 q11EdgeS001G005082F02LogH3 q11EdgeS001G005082F02LogH2 q11EdgeS001G005082F02LogH3_exact hBridge32
theorem q11EdgeS001G005082F02LogH1_exact : hsum (q11EdgeS001G005082F02LogY ^ 2) 1 5 = q11EdgeS001G005082F02LogH1 := by
  have hBridge1 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt2 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge6 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge8 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F02LogH1 = N3.frac (25001969200085266516952994288491006262637372811568241415235387393906962874053619565414261749989) (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F02LogH2 = N3.frac (64867066380946850566216049669453668144202435316329242287970683018106016) (319666780185596670699808415808414684799410234068254290648987857240484375) := rfl
  have hInt19 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (319666780185596670699808415808414684799410234068254290648987857240484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4665156943850592113929 : Int) * (64867066380946850566216049669453668144202435316329242287970683018106016 : Int) * (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 : Int) = (302615045154291497950308634585197215238612173598782161795082013272653279088417865931272296864 : Int) * 231797819034470899881225 * 319666780185596670699808415808414684799410234068254290648987857240484375 := rfl
  have hBridge23 : ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH2) = N3.frac (302615045154291497950308634585197215238612173598782161795082013272653279088417865931272296864) (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 + (302615045154291497950308634585197215238612173598782161795082013272653279088417865931272296864 : Int) * 3) * (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 : Int) = (25001969200085266516952994288491006262637372811568241415235387393906962874053619565414261749989 : Int) * 3 * 74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH2)) = N3.frac (25001969200085266516952994288491006262637372811568241415235387393906962874053619565414261749989) (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25001969200085266516952994288491006262637372811568241415235387393906962874053619565414261749989 : Int) * 74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 = (25001969200085266516952994288491006262637372811568241415235387393906962874053619565414261749989 : Int) * 74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH2)) = q11EdgeS001G005082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 1 4 q11EdgeS001G005082F02LogH2 q11EdgeS001G005082F02LogH1 q11EdgeS001G005082F02LogH2_exact hBridge32
theorem q11EdgeS001G005082F02LogH0_exact : hsum (q11EdgeS001G005082F02LogY ^ 2) 0 6 = q11EdgeS001G005082F02LogH0 := by
  have hBridge1 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt2 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge6 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge8 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F02LogH0 = N3.frac (17292407384242707622579408304769001036115007360756662248949410230519777920383371297237755071390902435698058541017731156) (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F02LogH1 = N3.frac (25001969200085266516952994288491006262637372811568241415235387393906962874053619565414261749989) (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375) := rfl
  have hInt19 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4665156943850592113929 : Int) * (25001969200085266516952994288491006262637372811568241415235387393906962874053619565414261749989 : Int) * (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 : Int) = (116638110223716415117856964523295573186973049555608112867136214131005818578445039635266375525620184722155070402496781 : Int) * 231797819034470899881225 * 74098062464792925057008056961717427142196281913908377760320916141902928784895605098448968359375 := rfl
  have hBridge23 : ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH1) = N3.frac (116638110223716415117856964523295573186973049555608112867136214131005818578445039635266375525620184722155070402496781) (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 + (116638110223716415117856964523295573186973049555608112867136214131005818578445039635266375525620184722155070402496781 : Int) * 1) * (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 : Int) = (17292407384242707622579408304769001036115007360756662248949410230519777920383371297237755071390902435698058541017731156 : Int) * 1 * 17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH1)) = N3.frac (17292407384242707622579408304769001036115007360756662248949410230519777920383371297237755071390902435698058541017731156) (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17292407384242707622579408304769001036115007360756662248949410230519777920383371297237755071390902435698058541017731156 : Int) * 17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 = (17292407384242707622579408304769001036115007360756662248949410230519777920383371297237755071390902435698058541017731156 : Int) * 17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082F02LogY ^ 2) * q11EdgeS001G005082F02LogH1)) = q11EdgeS001G005082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 0 5 q11EdgeS001G005082F02LogH1 q11EdgeS001G005082F02LogH0 q11EdgeS001G005082F02LogH1_exact hBridge32
theorem q11EdgeS001G005082F02LogP0_exact : (q11EdgeS001G005082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082F02LogP0 := by
  have hBridge1 : q11EdgeS001G005082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082F02LogP1_exact : (q11EdgeS001G005082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082F02LogP1 := by
  have hBridge1 : q11EdgeS001G005082F02LogP1 = N3.frac (4665156943850592113929) (231797819034470899881225) := rfl
  have hBridge2 : q11EdgeS001G005082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt4 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge8 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge10 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4665156943850592113929 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 1 * 231797819034470899881225 := rfl
  have hBridge15 : (q11EdgeS001G005082F02LogP0 * (q11EdgeS001G005082F02LogY ^ 2)) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4665156943850592113929 : Int) * 231797819034470899881225 = (4665156943850592113929 : Int) * 231797819034470899881225 := rfl
  have hBridge19 : (q11EdgeS001G005082F02LogP0 * (q11EdgeS001G005082F02LogY ^ 2)) = q11EdgeS001G005082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 0 q11EdgeS001G005082F02LogP0 q11EdgeS001G005082F02LogP1 q11EdgeS001G005082F02LogP0_exact hBridge19
theorem q11EdgeS001G005082F02LogP2_exact : (q11EdgeS001G005082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082F02LogP2 := by
  have hBridge1 : q11EdgeS001G005082F02LogP2 = N3.frac (21763689310757396661637349662372204915817041) (53730228909137319824058871035171437719107500625) := rfl
  have hBridge2 : q11EdgeS001G005082F02LogP1 = N3.frac (4665156943850592113929) (231797819034470899881225) := rfl
  have hBridge3 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt4 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge8 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge10 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge9.trans hBridge8
  have hInt11 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53730228909137319824058871035171437719107500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4665156943850592113929 : Int) * (4665156943850592113929 : Int) * (53730228909137319824058871035171437719107500625 : Int) = (21763689310757396661637349662372204915817041 : Int) * 231797819034470899881225 * 231797819034470899881225 := rfl
  have hBridge15 : (q11EdgeS001G005082F02LogP1 * (q11EdgeS001G005082F02LogY ^ 2)) = N3.frac (21763689310757396661637349662372204915817041) (53730228909137319824058871035171437719107500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53730228909137319824058871035171437719107500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53730228909137319824058871035171437719107500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21763689310757396661637349662372204915817041 : Int) * 53730228909137319824058871035171437719107500625 = (21763689310757396661637349662372204915817041 : Int) * 53730228909137319824058871035171437719107500625 := rfl
  have hBridge19 : (q11EdgeS001G005082F02LogP1 * (q11EdgeS001G005082F02LogY ^ 2)) = q11EdgeS001G005082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 1 q11EdgeS001G005082F02LogP1 q11EdgeS001G005082F02LogP2 q11EdgeS001G005082F02LogP1_exact hBridge19
theorem q11EdgeS001G005082F02LogP3_exact : (q11EdgeS001G005082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082F02LogP3 := by
  have hBridge1 : q11EdgeS001G005082F02LogP3 = N3.frac (101531026311886776122373618552029278400940707547023245392391664089) (12454549877360909248044483732795377329847151976685232103207319113265625) := rfl
  have hBridge2 : q11EdgeS001G005082F02LogP2 = N3.frac (21763689310757396661637349662372204915817041) (53730228909137319824058871035171437719107500625) := rfl
  have hBridge3 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt4 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge8 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge10 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge9.trans hBridge8
  have hInt11 : (53730228909137319824058871035171437719107500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12454549877360909248044483732795377329847151976685232103207319113265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21763689310757396661637349662372204915817041 : Int) * (4665156943850592113929 : Int) * (12454549877360909248044483732795377329847151976685232103207319113265625 : Int) = (101531026311886776122373618552029278400940707547023245392391664089 : Int) * 53730228909137319824058871035171437719107500625 * 231797819034470899881225 := rfl
  have hBridge15 : (q11EdgeS001G005082F02LogP2 * (q11EdgeS001G005082F02LogY ^ 2)) = N3.frac (101531026311886776122373618552029278400940707547023245392391664089) (12454549877360909248044483732795377329847151976685232103207319113265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12454549877360909248044483732795377329847151976685232103207319113265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12454549877360909248044483732795377329847151976685232103207319113265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101531026311886776122373618552029278400940707547023245392391664089 : Int) * 12454549877360909248044483732795377329847151976685232103207319113265625 = (101531026311886776122373618552029278400940707547023245392391664089 : Int) * 12454549877360909248044483732795377329847151976685232103207319113265625 := rfl
  have hBridge19 : (q11EdgeS001G005082F02LogP2 * (q11EdgeS001G005082F02LogY ^ 2)) = q11EdgeS001G005082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 2 q11EdgeS001G005082F02LogP2 q11EdgeS001G005082F02LogP3 q11EdgeS001G005082F02LogP2_exact hBridge19
theorem q11EdgeS001G005082F02LogP4_exact : (q11EdgeS001G005082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082F02LogP4 := by
  have hBridge1 : q11EdgeS001G005082F02LogP4 = N3.frac (473658172415175767357186597590463532668740155532084609479320197569738654577580585995681) (2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625) := rfl
  have hBridge2 : q11EdgeS001G005082F02LogP3 = N3.frac (101531026311886776122373618552029278400940707547023245392391664089) (12454549877360909248044483732795377329847151976685232103207319113265625) := rfl
  have hBridge3 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt4 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge8 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge10 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge9.trans hBridge8
  have hInt11 : (12454549877360909248044483732795377329847151976685232103207319113265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101531026311886776122373618552029278400940707547023245392391664089 : Int) * (4665156943850592113929 : Int) * (2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625 : Int) = (473658172415175767357186597590463532668740155532084609479320197569738654577580585995681 : Int) * 12454549877360909248044483732795377329847151976685232103207319113265625 * 231797819034470899881225 := rfl
  have hBridge15 : (q11EdgeS001G005082F02LogP3 * (q11EdgeS001G005082F02LogY ^ 2)) = N3.frac (473658172415175767357186597590463532668740155532084609479320197569738654577580585995681) (2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473658172415175767357186597590463532668740155532084609479320197569738654577580585995681 : Int) * 2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625 = (473658172415175767357186597590463532668740155532084609479320197569738654577580585995681 : Int) * 2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625 := rfl
  have hBridge19 : (q11EdgeS001G005082F02LogP3 * (q11EdgeS001G005082F02LogY ^ 2)) = q11EdgeS001G005082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 3 q11EdgeS001G005082F02LogP3 q11EdgeS001G005082F02LogP4 q11EdgeS001G005082F02LogP3_exact hBridge19
theorem q11EdgeS001G005082F02LogP5_exact : (q11EdgeS001G005082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082F02LogP5 := by
  have hBridge1 : q11EdgeS001G005082F02LogP5 = N3.frac (2209689712054238215806102928092142081672459889707093214967138326373699409958788733496968388335599875053940649) (669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625) := rfl
  have hBridge2 : q11EdgeS001G005082F02LogP4 = N3.frac (473658172415175767357186597590463532668740155532084609479320197569738654577580585995681) (2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625) := rfl
  have hBridge3 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt4 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge8 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge10 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge9.trans hBridge8
  have hInt11 : (2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (473658172415175767357186597590463532668740155532084609479320197569738654577580585995681 : Int) * (4665156943850592113929 : Int) * (669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625 : Int) = (2209689712054238215806102928092142081672459889707093214967138326373699409958788733496968388335599875053940649 : Int) * 2886937498628295781441872349157821836708946048593832899752762966567646576034893705134375390625 * 231797819034470899881225 := rfl
  have hBridge15 : (q11EdgeS001G005082F02LogP4 * (q11EdgeS001G005082F02LogY ^ 2)) = N3.frac (2209689712054238215806102928092142081672459889707093214967138326373699409958788733496968388335599875053940649) (669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2209689712054238215806102928092142081672459889707093214967138326373699409958788733496968388335599875053940649 : Int) * 669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625 = (2209689712054238215806102928092142081672459889707093214967138326373699409958788733496968388335599875053940649 : Int) * 669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625 := rfl
  have hBridge19 : (q11EdgeS001G005082F02LogP4 * (q11EdgeS001G005082F02LogY ^ 2)) = q11EdgeS001G005082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 4 q11EdgeS001G005082F02LogP4 q11EdgeS001G005082F02LogP5 q11EdgeS001G005082F02LogP4_exact hBridge19
theorem q11EdgeS001G005082F02LogP6_exact : (q11EdgeS001G005082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082F02LogP6 := by
  have hBridge1 : q11EdgeS001G005082F02LogP6 = N3.frac (10308549303945044848347151213847936766442001118499656373519555486468414826262206717888424849892838925125089801800715656534612199921) (155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625) := rfl
  have hBridge2 : q11EdgeS001G005082F02LogP5 = N3.frac (2209689712054238215806102928092142081672459889707093214967138326373699409958788733496968388335599875053940649) (669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625) := rfl
  have hBridge3 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hInt4 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge8 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge10 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge9.trans hBridge8
  have hInt11 : (669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2209689712054238215806102928092142081672459889707093214967138326373699409958788733496968388335599875053940649 : Int) * (4665156943850592113929 : Int) * (155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625 : Int) = (10308549303945044848347151213847936766442001118499656373519555486468414826262206717888424849892838925125089801800715656534612199921 : Int) * 669185815870869787303696805464118394659533804332508602704504182456705406563828295750746312825920087700359875478515625 * 231797819034470899881225 := rfl
  have hBridge15 : (q11EdgeS001G005082F02LogP5 * (q11EdgeS001G005082F02LogY ^ 2)) = N3.frac (10308549303945044848347151213847936766442001118499656373519555486468414826262206717888424849892838925125089801800715656534612199921) (155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10308549303945044848347151213847936766442001118499656373519555486468414826262206717888424849892838925125089801800715656534612199921 : Int) * 155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625 = (10308549303945044848347151213847936766442001118499656373519555486468414826262206717888424849892838925125089801800715656534612199921 : Int) * 155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625 := rfl
  have hBridge19 : (q11EdgeS001G005082F02LogP5 * (q11EdgeS001G005082F02LogY ^ 2)) = q11EdgeS001G005082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02LogY ^ 2) 5 q11EdgeS001G005082F02LogP5 q11EdgeS001G005082F02LogP6 q11EdgeS001G005082F02LogP5_exact hBridge19
def q11EdgeS001G005082F02LogPositive : QI := ⟨((3496531675287 : Rat) / 1099511627776), ((3496531675331 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082F02LogPositive_exact : logPos q11EdgeS001G005082F02LogArgument q11EdgeS001G005082F02LogK = q11EdgeS001G005082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082F02LogArgument q11EdgeS001G005082F02LogK q11EdgeS001G005082F02LogDown q11EdgeS001G005082F02LogUp q11EdgeS001G005082F02LogY q11EdgeS001G005082F02LogH0 q11EdgeS001G005082F02LogP6 q11EdgeS001G005082F02LogPositive
    q11EdgeS001G005082F02LogDown_exact q11EdgeS001G005082F02LogUp_exact q11EdgeS001G005082F02LogY_exact q11EdgeS001G005082F02LogH0_exact q11EdgeS001G005082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F02LogDown = N3.frac (206575952771) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G005082F02LogUp = N3.frac (826303811085) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082F02LogY = N3.frac (-68301954173) (481453859715) := rfl
  have hBridge7 : q11EdgeS001G005082F02LogH0 = N3.frac (17292407384242707622579408304769001036115007360756662248949410230519777920383371297237755071390902435698058541017731156) (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375) := rfl
  have hBridge8 : q11EdgeS001G005082F02LogP6 = N3.frac (10308549303945044848347151213847936766442001118499656373519555486468414826262206717888424849892838925125089801800715656534612199921) (155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206575952771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206575952770 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481453859715 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481453859714 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68301954173 : Int) * 1 < (0 : Int) * 481453859715 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68301954172 rfl
  have hBridge16 : q11EdgeS001G005082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082F02LogY) = N3.frac (68301954173) (481453859715) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68301954173) (481453859715))
  have hInt18 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68301954173 : Int) * (17292407384242707622579408304769001036115007360756662248949410230519777920383371297237755071390902435698058541017731156 : Int) * (8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125 : Int) = (-1181105216699392218346856526085787926119716750711959223532181734960339237488162268935176708371539761532162873733664314197546313988 : Int) * 481453859715 * 17175769274018991207461551340245705462928034311201054136082274016388772101804926257602488695865282250975903470615234375 := rfl
  have hBridge22 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0) = N3.frac (-1181105216699392218346856526085787926119716750711959223532181734960339237488162268935176708371539761532162873733664314197546313988) (8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1181105216699392218346856526085787926119716750711959223532181734960339237488162268935176708371539761532162873733664314197546313988 : Int) * (8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125 : Int) = (-2362210433398784436693713052171575852239433501423918447064363469920678474976324537870353416743079523064325747467328628395092627976 : Int) * 1 * 8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0)) = N3.frac (-2362210433398784436693713052171575852239433501423918447064363469920678474976324537870353416743079523064325747467328628395092627976) (8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74681106702049842835078851325729153483791054128742563180261203279013705518155368607358116717165049467124944544815196405087588236087598426464774169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68301954173 : Int) * (10308549303945044848347151213847936766442001118499656373519555486468414826262206717888424849892838925125089801800715656534612199921 : Int) * (74681106702049842835078851325729153483791054128742563180261203279013705518155368607358116717165049467124944544815196405087588236087598426464774169921875 : Int) = (704094062148165501342236857003343100012123364658178272140380049556096391075315000127067933424535088224764461935102133651230690467330856220333 : Int) * 481453859715 * 155115812647670639590811430214954369864337674102516906395720914153215359103823045373335847070715698244228260096243180047443995047851806640625 := rfl
  have hBridge32 : ((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) = N3.frac (704094062148165501342236857003343100012123364658178272140380049556096391075315000127067933424535088224764461935102133651230690467330856220333) (74681106702049842835078851325729153483791054128742563180261203279013705518155368607358116717165049467124944544815196405087588236087598426464774169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481453859715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68301954173 : Int) * (-68301954173 : Int) * (231797819034470899881225 : Int) = (4665156943850592113929 : Int) * 481453859715 * 481453859715 := rfl
  have hBridge37 : (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) = N3.frac (4665156943850592113929) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082F02LogY ^ 2) = (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogY) := pow_two q11EdgeS001G005082F02LogY
  have hBridge39 : (q11EdgeS001G005082F02LogY ^ 2) = N3.frac (4665156943850592113929) (231797819034470899881225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231797819034470899881225 - (4665156943850592113929 : Int) * 1) * (231797819034470899881225 : Int) = (227132662090620307767296 : Int) * 1 * 231797819034470899881225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2)) = N3.frac (227132662090620307767296) (231797819034470899881225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (74681106702049842835078851325729153483791054128742563180261203279013705518155368607358116717165049467124944544815196405087588236087598426464774169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231797819034470899881225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (73178076669426006890870376705590547882558027634535156253125289495590071321635116653686782022748603910489059874523947228840037615890057291366400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227132662090620307767296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (704094062148165501342236857003343100012123364658178272140380049556096391075315000127067933424535088224764461935102133651230690467330856220333 : Int) * 231797819034470899881225 * (73178076669426006890870376705590547882558027634535156253125289495590071321635116653686782022748603910489059874523947228840037615890057291366400000000000 : Int) = (704094062148165501342236857003343100012123364658178272140380049556096391075315000127067933424535088224764461935102133651230690467330856220333 : Int) * 74681106702049842835078851325729153483791054128742563180261203279013705518155368607358116717165049467124944544815196405087588236087598426464774169921875 * (227132662090620307767296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2))) = N3.frac (704094062148165501342236857003343100012123364658178272140380049556096391075315000127067933424535088224764461935102133651230690467330856220333) (73178076669426006890870376705590547882558027634535156253125289495590071321635116653686782022748603910489059874523947228840037615890057291366400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73178076669426006890870376705590547882558027634535156253125289495590071321635116653686782022748603910489059874523947228840037615890057291366400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36589038334713003445435188352795273941279013817267578126562644747795035660817558326843391011374301955244529937261973614420018807945028645683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (704094062148165501342236857003343100012123364658178272140380049556096391075315000127067933424535088224764461935102133651230690467330856220333 : Int) * (36589038334713003445435188352795273941279013817267578126562644747795035660817558326843391011374301955244529937261973614420018807945028645683200000000000 : Int) = (704094062148165501342236857003343100012123364658178272140380049556096391075315000127067933424535088224764461935102133651230690467330856220333 : Int) * 1 * 73178076669426006890870376705590547882558027634535156253125289495590071321635116653686782022748603910489059874523947228840037615890057291366400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2)))) = N3.frac (704094062148165501342236857003343100012123364658178272140380049556096391075315000127067933424535088224764461935102133651230690467330856220333) (36589038334713003445435188352795273941279013817267578126562644747795035660817558326843391011374301955244529937261973614420018807945028645683200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G005082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G005082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G005082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G005082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826303811085 : Int) * 274877906944 - (206575952771 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G005082F02LogUp - q11EdgeS001G005082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826303811084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206575952771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (826303811084 : Int) = (1 : Int) * 1099511627776 * (206575952771 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082F02LogUp - q11EdgeS001G005082F02LogDown) / q11EdgeS001G005082F02LogDown) = N3.frac (1) (826303811084) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36589038334713003445435188352795273941279013817267578126562644747795035660817558326843391011374301955244529937261973614420018807945028645683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (563471190354580253059701900633047218695696812785920703149064729116043549176590398233388221575164250110765761033834393662068289642353441143521280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2362210433398784436693713052171575852239433501423918447064363469920678474976324537870353416743079523064325747467328628395092627976 : Int) * 36589038334713003445435188352795273941279013817267578126562644747795035660817558326843391011374301955244529937261973614420018807945028645683200000000000 - (704094062148165501342236857003343100012123364658178272140380049556096391075315000127067933424535088224764461935102133651230690467330856220333 : Int) * 8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125) * (563471190354580253059701900633047218695696812785920703149064729116043549176590398233388221575164250110765761033834393662068289642353441143521280000000000 : Int) = (-160960543257674204503920460717380932282580182650134985979035071885904880572154272821354783276315692450183302163519823246454030207981397814895765698034997 : Int) * 8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125 * 36589038334713003445435188352795273941279013817267578126562644747795035660817558326843391011374301955244529937261973614420018807945028645683200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2))))) = N3.frac (-160960543257674204503920460717380932282580182650134985979035071885904880572154272821354783276315692450183302163519823246454030207981397814895765698034997) (563471190354580253059701900633047218695696812785920703149064729116043549176590398233388221575164250110765761033834393662068289642353441143521280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (563471190354580253059701900633047218695696812785920703149064729116043549176590398233388221575164250110765761033834393662068289642353441143521280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-160960543257674204503920460717380932282580182650134985979035071885904880572154272821354783276315692450183302163519823246454030207981397814895765698034997 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 563471190354580253059701900633047218695696812785920703149064729116043549176590398233388221575164250110765761033834393662068289642353441143521280000000000) * (5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000 : Int) = (17498845618627866778412861214044611802392778341584721723506709577787976502615156056094327982746237178771680450162194359837967932444708442818367735916363380591987 : Int) * 563471190354580253059701900633047218695696812785920703149064729116043549176590398233388221575164250110765761033834393662068289642353441143521280000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2))))) + ((q11EdgeS001G005082F02LogK : Rat) * L2.lo)) = N3.frac (17498845618627866778412861214044611802392778341584721723506709577787976502615156056094327982746237178771680450162194359837967932444708442818367735916363380591987) (5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36589038334713003445435188352795273941279013817267578126562644747795035660817558326843391011374301955244529937261973614420018807945028645683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2362210433398784436693713052171575852239433501423918447064363469920678474976324537870353416743079523064325747467328628395092627976 : Int) * 36589038334713003445435188352795273941279013817267578126562644747795035660817558326843391011374301955244529937261973614420018807945028645683200000000000 + (704094062148165501342236857003343100012123364658178272140380049556096391075315000127067933424535088224764461935102133651230690467330856220333 : Int) * 8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125) * (2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000 : Int) = (-804802716179940536948784816380200185434386075848807931737815905519905875229132519881175406362010000503538107230985389094264422457617462742509876632243703 : Int) * 8269340410550746787043012200222926111579762964405698971193475673984629494403494664723668544813996901400232051386968675523095703125 * 36589038334713003445435188352795273941279013817267578126562644747795035660817558326843391011374301955244529937261973614420018807945028645683200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2))))) = N3.frac (-804802716179940536948784816380200185434386075848807931737815905519905875229132519881175406362010000503538107230985389094264422457617462742509876632243703) (2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826303811084 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-804802716179940536948784816380200185434386075848807931737815905519905875229132519881175406362010000503538107230985389094264422457617462742509876632243703 : Int) * 826303811084 + (1 : Int) * 2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000) * (2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000 : Int) = (-804802716176530948472995375983522411295638574579176616970370674560805380114732307879401963999152530940934584629907693100582692355030442095700276632243703 : Int) * 2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000 * 826303811084 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2))))) + ((q11EdgeS001G005082F02LogUp - q11EdgeS001G005082F02LogDown) / q11EdgeS001G005082F02LogDown)) = N3.frac (-804802716176530948472995375983522411295638574579176616970370674560805380114732307879401963999152530940934584629907693100582692355030442095700276632243703) (2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-804802716176530948472995375983522411295638574579176616970370674560805380114732307879401963999152530940934584629907693100582692355030442095700276632243703 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000) * (5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000 : Int) = (17498845618846304423062653611236499998571987103669339874663344548859005878249464014014783141167801028900228559004128987541984734614088143639325273219078454866573 : Int) * 2817355951772901265298509503165236093478484063929603515745323645580217745882951991166941107875821250553828805169171968310341448211767205717606400000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2))))) + ((q11EdgeS001G005082F02LogUp - q11EdgeS001G005082F02LogDown) / q11EdgeS001G005082F02LogDown)) + ((q11EdgeS001G005082F02LogK : Rat) * L2.hi)) = N3.frac (17498845618846304423062653611236499998571987103669339874663344548859005878249464014014783141167801028900228559004128987541984734614088143639325273219078454866573) (5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496531675287 : Int) * 5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000 ≤ (17498845618627866778412861214044611802392778341584721723506709577787976502615156056094327982746237178771680450162194359837967932444708442818367735916363380591987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1922526856417913949577247583242428287763045064925511441087995294823168843411937004842723873473391996324225124269739598487500747693822476273999589013832872230912 rfl
  have hInt115 : (17498845618627866778412861214044611802392778341584721723506709577787976502615156056094327982746237178771680450162194359837967932444708442818367735916363380591987 : Int) * 1099511627776 < ((3496531675287 : Int)+1) * 5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3580121486888533834208903790127173457312119122436995425602089950450693941515703602905207977846571383663721760826299402118634893344785347393200410986167127769087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2))))) + ((q11EdgeS001G005082F02LogK : Rat) * L2.lo))) = N3.frac (3496531675287) 1099511627776 := root129_rdn_cert (3496531675287 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496531675331 : Int)-1) * 5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000 < (17498845618846304423062653611236499998571987103669339874663344548859005878249464014014783141167801028900228559004128987541984734614088143639325273219078454866573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5483378330689355343694860532351803056911399437965050358368508667637964415913554034591277941072604657164469860964122259332511096896591433268891368996628120731647 rfl
  have hInt119 : (17498845618846304423062653611236499998571987103669339874663344548859005878249464014014783141167801028900228559004128987541984734614088143639325273219078454866573 : Int) * 1099511627776 ≤ (3496531675331 : Int) * 5502648343306447783786151373369601745075164187362506866690085245273862784927640607747931851319963379987946885096039000606135641038607823667200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19270012617092440091290841017798688163764749397456508321576577635898369014086573156653910247358722823477024131916741273624544142016390398308631003371879268352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2))))) + ((q11EdgeS001G005082F02LogUp - q11EdgeS001G005082F02LogDown) / q11EdgeS001G005082F02LogDown)) + ((q11EdgeS001G005082F02LogK : Rat) * L2.hi))) = N3.frac (3496531675331) 1099511627776 := root129_rup_cert (3496531675331 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082F02LogPositive.lo = N3.frac (3496531675287) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G005082F02LogPositive.hi = N3.frac (3496531675331) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496531675287 : Int) * 1099511627776 = (3496531675287 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2))))) + ((q11EdgeS001G005082F02LogK : Rat) * L2.lo))) = q11EdgeS001G005082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496531675331 : Int) * 1099511627776 = (3496531675331 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082F02LogY * q11EdgeS001G005082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082F02LogY) * q11EdgeS001G005082F02LogP6) / ((1 : Rat) - (q11EdgeS001G005082F02LogY ^ 2))))) + ((q11EdgeS001G005082F02LogUp - q11EdgeS001G005082F02LogDown) / q11EdgeS001G005082F02LogDown)) + ((q11EdgeS001G005082F02LogK : Rat) * L2.hi))) = q11EdgeS001G005082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082F02LogValue : QI := ⟨((3496531675287 : Rat) / 1099511627776), ((3496531675331 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082F02LogValue_exact : logI q11EdgeS001G005082F02LogArgument = q11EdgeS001G005082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082F02LogArgument q11EdgeS001G005082F02LogK q11EdgeS001G005082F02LogPositive q11EdgeS001G005082F02LogValue q11EdgeS001G005082F02LogK_exact q11EdgeS001G005082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F02LogArgument = N3.frac (602681643130697986879888752734999406288179561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (602681643130697986879888752734999406288179561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602681643130697986879888752734999406288179560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082F02LogPositive.lo = N3.frac (3496531675287) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G005082F02LogPositive.hi = N3.frac (3496531675331) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G005082F02LogValue.lo = N3.frac (3496531675287) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G005082F02LogValue.hi = N3.frac (3496531675331) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496531675287 : Int) * 1099511627776 = (3496531675287 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G005082F02LogPositive.lo = q11EdgeS001G005082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496531675331 : Int) * 1099511627776 = (3496531675331 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G005082F02LogPositive.hi = q11EdgeS001G005082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082F02AtanMagnitude : Rat := ((24546320436570751641581 : Rat) / 399745113650000000000)
def q11EdgeS001G005082F02AtanReduced : Rat := ((399745113650000000000 : Rat) / 24546320436570751641581)
def q11EdgeS001G005082F02AtanRatio : Rat := ((399745113650000000000 : Rat) / 24546320436570751641581)
def q11EdgeS001G005082F02AtanDown : Rat := ((8952958993 : Rat) / 549755813888)
def q11EdgeS001G005082F02AtanUp : Rat := ((17905917987 : Rat) / 1099511627776)
def q11EdgeS001G005082F02AtanIndex : Nat := 0
theorem q11EdgeS001G005082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082F02AtanArgument = q11EdgeS001G005082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082F02AtanArgument = N3.frac (24546320436570751641581) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (24546320436570751641581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24546320436570751641581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082F02AtanMagnitude = N3.frac (24546320436570751641581) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24546320436570751641581 : Int) * 399745113650000000000 = (24546320436570751641581 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082F02AtanArgument = q11EdgeS001G005082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082F02AtanMagnitude = q11EdgeS001G005082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G005082F02AtanMagnitude = N3.frac (24546320436570751641581) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (24546320436570751641581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24146575322920751641580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (24546320436570751641581 : Int) = (399745113650000000000 : Int) * 1 * (24546320436570751641581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082F02AtanMagnitude) = N3.frac (399745113650000000000) (24546320436570751641581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082F02AtanReduced = N3.frac (399745113650000000000) (24546320436570751641581) := rfl
  have hInt14 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 24546320436570751641581 = (399745113650000000000 : Int) * 24546320436570751641581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082F02AtanMagnitude) = q11EdgeS001G005082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082F02AtanIndex_exact : atIdx q11EdgeS001G005082F02AtanReduced = q11EdgeS001G005082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G005082F02AtanReduced = N3.frac (399745113650000000000) (24546320436570751641581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24546320436570751641581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24546320436570751641580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 24546320436570751641581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21348359527370751641580 rfl
  have hBridge13 : q11EdgeS001G005082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082F02AtanIndex]
theorem q11EdgeS001G005082F02AtanRatio_exact : (q11EdgeS001G005082F02AtanReduced - (q11EdgeS001G005082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082F02AtanReduced * ((q11EdgeS001G005082F02AtanIndex : Rat) / 4)) = q11EdgeS001G005082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G005082F02AtanReduced = N3.frac (399745113650000000000) (24546320436570751641581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 24546320436570751641581) * (24546320436570751641581 : Int) = (399745113650000000000 : Int) * 24546320436570751641581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082F02AtanReduced - ((q11EdgeS001G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (24546320436570751641581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24546320436570751641581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082F02AtanReduced * ((q11EdgeS001G005082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082F02AtanReduced * ((q11EdgeS001G005082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (24546320436570751641581 : Int) = (399745113650000000000 : Int) * 24546320436570751641581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082F02AtanReduced - ((q11EdgeS001G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082F02AtanReduced * ((q11EdgeS001G005082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (24546320436570751641581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082F02AtanRatio = N3.frac (399745113650000000000) (24546320436570751641581) := rfl
  have hInt35 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24546320436570751641581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 24546320436570751641581 = (399745113650000000000 : Int) * 24546320436570751641581 := rfl
  have hBridge38 : ((q11EdgeS001G005082F02AtanReduced - ((q11EdgeS001G005082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082F02AtanReduced * ((q11EdgeS001G005082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082F02AtanDown_exact : rdn q11EdgeS001G005082F02AtanRatio = q11EdgeS001G005082F02AtanDown := by
  have hBridge1 : q11EdgeS001G005082F02AtanRatio = N3.frac (399745113650000000000) (24546320436570751641581) := rfl
  have hInt2 : 0 < (24546320436570751641581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17905917986 : Int) * 24546320436570751641581 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9502022761875746624134 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((17905917986 : Int)+1) * 24546320436570751641581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15044297674695005017446 rfl
  have hBridge5 : (rdn q11EdgeS001G005082F02AtanRatio) = N3.frac (17905917986) 1099511627776 := root129_rdn_cert (17905917986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17905917986 : Int) * 549755813888 = (8952958993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082F02AtanRatio) = q11EdgeS001G005082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082F02AtanUp_exact : rup q11EdgeS001G005082F02AtanRatio = q11EdgeS001G005082F02AtanUp := by
  have hBridge1 : q11EdgeS001G005082F02AtanRatio = N3.frac (399745113650000000000) (24546320436570751641581) := rfl
  have hInt2 : 0 < (24546320436570751641581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17905917987 : Int)-1) * 24546320436570751641581 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9502022761875746624133 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (17905917987 : Int) * 24546320436570751641581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15044297674695005017447 rfl
  have hBridge5 : (rup q11EdgeS001G005082F02AtanRatio) = N3.frac (17905917987) 1099511627776 := root129_rup_cert (17905917987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082F02AtanUp = N3.frac (17905917987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17905917987 : Int) * 1099511627776 = (17905917987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082F02AtanRatio) = q11EdgeS001G005082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082F02AtanH0 : Rat := ((794274232807411109082359409014089782497656609082316239093609729028559072208233543333871349681695337167712618299322406607 : Rat) / (315 * 2 ^ 390))
def q11EdgeS001G005082F02AtanH1 : Rat := ((875949049491636485010258867100352726473025414049707263192666521083826443610802046913256757818897 : Rat) / (315 * 2 ^ 312))
def q11EdgeS001G005082F02AtanH2 : Rat := ((1738910670396580697003361125369213548242955776878310849670902646656465167 : Rat) / (315 * 2 ^ 234))
def q11EdgeS001G005082F02AtanH3 : Rat := ((821925129255564470104589006112411308807057756765 : Rat) / (63 * 2 ^ 156))
def q11EdgeS001G005082F02AtanH4 : Rat := ((302165873151605197661413 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G005082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082F02AtanP1 : Rat := ((80155474730339574049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G005082F02AtanP2 : Rat := ((6424900129246106011107281874074754254401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G005082F02AtanP3 : Rat := ((514990919954741713675519555112060945448963219217576923639649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G005082F02AtanP4 : Rat := ((41279341670786629726082269659867638278662361006674810037830812253499049427868801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G005082F02AtanP5 : Rat := ((3308765228177791071422057628493715692405612682607012865545834296871569462588438122942771272196345249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G005082F02AtanP6 : Rat := ((265215647635831186978313106811330592443241489099598942714002623874204895661218979229103845898697739840755651849204843201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G005082F02AtanH6_exact : hsum (-q11EdgeS001G005082F02AtanDown ^ 2) 6 0 = q11EdgeS001G005082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge8 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (-80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082F02AtanH5_exact : hsum (-q11EdgeS001G005082F02AtanDown ^ 2) 5 1 = q11EdgeS001G005082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge8 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (-80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-80155474730339574049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH6)) = q11EdgeS001G005082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F02AtanDown ^ 2) 5 0 q11EdgeS001G005082F02AtanH6 q11EdgeS001G005082F02AtanH5 q11EdgeS001G005082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_708a2b8e9fd8a418 : q11EdgeS001G005082F02AtanH4 = N3.frac (302165873151605197661413) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanH4_exact : hsum (-q11EdgeS001G005082F02AtanDown ^ 2) 4 2 = q11EdgeS001G005082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge8 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (-80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F02AtanH4 = N3.frac (302165873151605197661413) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_708a2b8e9fd8a418
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-80155474730339574049 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-7286861339121779459 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH5) = N3.frac (-7286861339121779459) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-7286861339121779459 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302165873151605197661413 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH5)) = N3.frac (302165873151605197661413) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302165873151605197661413 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302165873151605197661413 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH5)) = q11EdgeS001G005082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F02AtanDown ^ 2) 4 1 q11EdgeS001G005082F02AtanH5 q11EdgeS001G005082F02AtanH4 q11EdgeS001G005082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9236463e7b6a9fb : q11EdgeS001G005082F02AtanH3 = N3.frac (821925129255564470104589006112411308807057756765) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanH3_exact : hsum (-q11EdgeS001G005082F02AtanDown ^ 2) 3 3 = q11EdgeS001G005082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge8 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (-80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F02AtanH3 = N3.frac (821925129255564470104589006112411308807057756765) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9236463e7b6a9fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F02AtanH4 = N3.frac (302165873151605197661413) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_708a2b8e9fd8a418
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-80155474730339574049 : Int) * (302165873151605197661413 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-24220249009774483569101755785412821343471237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH4) = N3.frac (-24220249009774483569101755785412821343471237) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-24220249009774483569101755785412821343471237 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821925129255564470104589006112411308807057756765 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH4)) = N3.frac (821925129255564470104589006112411308807057756765) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821925129255564470104589006112411308807057756765 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821925129255564470104589006112411308807057756765 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH4)) = q11EdgeS001G005082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F02AtanDown ^ 2) 3 2 q11EdgeS001G005082F02AtanH4 q11EdgeS001G005082F02AtanH3 q11EdgeS001G005082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_124965b3cd6fd550 : q11EdgeS001G005082F02AtanH2 = N3.frac (1738910670396580697003361125369213548242955776878310849670902646656465167) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanH2_exact : hsum (-q11EdgeS001G005082F02AtanDown ^ 2) 2 4 = q11EdgeS001G005082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge8 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (-80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F02AtanH2 = N3.frac (1738910670396580697003361125369213548242955776878310849670902646656465167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_124965b3cd6fd550
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F02AtanH3 = N3.frac (821925129255564470104589006112411308807057756765) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9236463e7b6a9fb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-80155474730339574049 : Int) * (821925129255564470104589006112411308807057756765 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-65881798928275486039470384919373154944736821725312446010691548191485 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH3) = N3.frac (-65881798928275486039470384919373154944736821725312446010691548191485) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-65881798928275486039470384919373154944736821725312446010691548191485 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738910670396580697003361125369213548242955776878310849670902646656465167 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH3)) = N3.frac (1738910670396580697003361125369213548242955776878310849670902646656465167) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738910670396580697003361125369213548242955776878310849670902646656465167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738910670396580697003361125369213548242955776878310849670902646656465167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH3)) = q11EdgeS001G005082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F02AtanDown ^ 2) 2 3 q11EdgeS001G005082F02AtanH3 q11EdgeS001G005082F02AtanH2 q11EdgeS001G005082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93986701eb118dd3 : q11EdgeS001G005082F02AtanH1 = N3.frac (875949049491636485010258867100352726473025414049707263192666521083826443610802046913256757818897) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanH1_exact : hsum (-q11EdgeS001G005082F02AtanDown ^ 2) 1 5 = q11EdgeS001G005082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge8 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (-80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F02AtanH1 = N3.frac (875949049491636485010258867100352726473025414049707263192666521083826443610802046913256757818897) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93986701eb118dd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F02AtanH2 = N3.frac (1738910670396580697003361125369213548242955776878310849670902646656465167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_124965b3cd6fd550
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-80155474730339574049 : Int) * (1738910670396580697003361125369213548242955776878310849670902646656465167 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-139383210299290972074254570752633031990112698138599480924763374505865791413803682098785651183 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH2) = N3.frac (-139383210299290972074254570752633031990112698138599480924763374505865791413803682098785651183) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-139383210299290972074254570752633031990112698138599480924763374505865791413803682098785651183 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875949049491636485010258867100352726473025414049707263192666521083826443610802046913256757818897 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH2)) = N3.frac (875949049491636485010258867100352726473025414049707263192666521083826443610802046913256757818897) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875949049491636485010258867100352726473025414049707263192666521083826443610802046913256757818897 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875949049491636485010258867100352726473025414049707263192666521083826443610802046913256757818897 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH2)) = q11EdgeS001G005082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F02AtanDown ^ 2) 1 4 q11EdgeS001G005082F02AtanH2 q11EdgeS001G005082F02AtanH1 q11EdgeS001G005082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0ca5c839b06f86ef : q11EdgeS001G005082F02AtanH0 = N3.frac (794274232807411109082359409014089782497656609082316239093609729028559072208233543333871349681695337167712618299322406607) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanH0_exact : hsum (-q11EdgeS001G005082F02AtanDown ^ 2) 0 6 = q11EdgeS001G005082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge8 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (-80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F02AtanH0 = N3.frac (794274232807411109082359409014089782497656609082316239093609729028559072208233543333871349681695337167712618299322406607) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ca5c839b06f86ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F02AtanH1 = N3.frac (875949049491636485010258867100352726473025414049707263192666521083826443610802046913256757818897) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93986701eb118dd3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-80155474730339574049 : Int) * (875949049491636485010258867100352726473025414049707263192666521083826443610802046913256757818897 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-70212111901591837186039404805471812750934610267165732227866001034678705150222592240258016784562150949001985263003953 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH1) = N3.frac (-70212111901591837186039404805471812750934610267165732227866001034678705150222592240258016784562150949001985263003953) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-70212111901591837186039404805471812750934610267165732227866001034678705150222592240258016784562150949001985263003953 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794274232807411109082359409014089782497656609082316239093609729028559072208233543333871349681695337167712618299322406607 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH1)) = N3.frac (794274232807411109082359409014089782497656609082316239093609729028559072208233543333871349681695337167712618299322406607) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794274232807411109082359409014089782497656609082316239093609729028559072208233543333871349681695337167712618299322406607 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794274232807411109082359409014089782497656609082316239093609729028559072208233543333871349681695337167712618299322406607 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082F02AtanDown ^ 2)) * q11EdgeS001G005082F02AtanH1)) = q11EdgeS001G005082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F02AtanDown ^ 2) 0 5 q11EdgeS001G005082F02AtanH1 q11EdgeS001G005082F02AtanH0 q11EdgeS001G005082F02AtanH1_exact hBridge33
theorem q11EdgeS001G005082F02AtanP0_exact : (q11EdgeS001G005082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G005082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7749fcb622dca6c2 : q11EdgeS001G005082F02AtanP1 = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanP1_exact : (q11EdgeS001G005082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G005082F02AtanP1 = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7749fcb622dca6c2
  have hBridge2 : q11EdgeS001G005082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge10 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (80155474730339574049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F02AtanP0 * (q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80155474730339574049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (80155474730339574049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F02AtanP0 * (q11EdgeS001G005082F02AtanDown ^ 2)) = q11EdgeS001G005082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02AtanDown ^ 2) 0 q11EdgeS001G005082F02AtanP0 q11EdgeS001G005082F02AtanP1 q11EdgeS001G005082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f9b4a5a4b673985c : q11EdgeS001G005082F02AtanP2 = N3.frac (6424900129246106011107281874074754254401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanP2_exact : (q11EdgeS001G005082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G005082F02AtanP2 = N3.frac (6424900129246106011107281874074754254401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f9b4a5a4b673985c
  have hBridge2 : q11EdgeS001G005082F02AtanP1 = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7749fcb622dca6c2
  have hBridge3 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge10 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80155474730339574049 : Int) * (80155474730339574049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6424900129246106011107281874074754254401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F02AtanP1 * (q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (6424900129246106011107281874074754254401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6424900129246106011107281874074754254401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6424900129246106011107281874074754254401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F02AtanP1 * (q11EdgeS001G005082F02AtanDown ^ 2)) = q11EdgeS001G005082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02AtanDown ^ 2) 1 q11EdgeS001G005082F02AtanP1 q11EdgeS001G005082F02AtanP2 q11EdgeS001G005082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9881a22bd276cd13 : q11EdgeS001G005082F02AtanP3 = N3.frac (514990919954741713675519555112060945448963219217576923639649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanP3_exact : (q11EdgeS001G005082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G005082F02AtanP3 = N3.frac (514990919954741713675519555112060945448963219217576923639649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9881a22bd276cd13
  have hBridge2 : q11EdgeS001G005082F02AtanP2 = N3.frac (6424900129246106011107281874074754254401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f9b4a5a4b673985c
  have hBridge3 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge10 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6424900129246106011107281874074754254401 : Int) * (80155474730339574049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (514990919954741713675519555112060945448963219217576923639649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F02AtanP2 * (q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (514990919954741713675519555112060945448963219217576923639649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (514990919954741713675519555112060945448963219217576923639649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (514990919954741713675519555112060945448963219217576923639649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F02AtanP2 * (q11EdgeS001G005082F02AtanDown ^ 2)) = q11EdgeS001G005082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02AtanDown ^ 2) 2 q11EdgeS001G005082F02AtanP2 q11EdgeS001G005082F02AtanP3 q11EdgeS001G005082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_99f8d02324bc7fed : q11EdgeS001G005082F02AtanP4 = N3.frac (41279341670786629726082269659867638278662361006674810037830812253499049427868801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanP4_exact : (q11EdgeS001G005082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G005082F02AtanP4 = N3.frac (41279341670786629726082269659867638278662361006674810037830812253499049427868801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_99f8d02324bc7fed
  have hBridge2 : q11EdgeS001G005082F02AtanP3 = N3.frac (514990919954741713675519555112060945448963219217576923639649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9881a22bd276cd13
  have hBridge3 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge10 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (514990919954741713675519555112060945448963219217576923639649 : Int) * (80155474730339574049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (41279341670786629726082269659867638278662361006674810037830812253499049427868801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F02AtanP3 * (q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (41279341670786629726082269659867638278662361006674810037830812253499049427868801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41279341670786629726082269659867638278662361006674810037830812253499049427868801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (41279341670786629726082269659867638278662361006674810037830812253499049427868801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F02AtanP3 * (q11EdgeS001G005082F02AtanDown ^ 2)) = q11EdgeS001G005082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02AtanDown ^ 2) 3 q11EdgeS001G005082F02AtanP3 q11EdgeS001G005082F02AtanP4 q11EdgeS001G005082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_98466dda8847f99f : q11EdgeS001G005082F02AtanP5 = N3.frac (3308765228177791071422057628493715692405612682607012865545834296871569462588438122942771272196345249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanP5_exact : (q11EdgeS001G005082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G005082F02AtanP5 = N3.frac (3308765228177791071422057628493715692405612682607012865545834296871569462588438122942771272196345249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_98466dda8847f99f
  have hBridge2 : q11EdgeS001G005082F02AtanP4 = N3.frac (41279341670786629726082269659867638278662361006674810037830812253499049427868801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_99f8d02324bc7fed
  have hBridge3 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge10 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41279341670786629726082269659867638278662361006674810037830812253499049427868801 : Int) * (80155474730339574049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3308765228177791071422057628493715692405612682607012865545834296871569462588438122942771272196345249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F02AtanP4 * (q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (3308765228177791071422057628493715692405612682607012865545834296871569462588438122942771272196345249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3308765228177791071422057628493715692405612682607012865545834296871569462588438122942771272196345249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3308765228177791071422057628493715692405612682607012865545834296871569462588438122942771272196345249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F02AtanP4 * (q11EdgeS001G005082F02AtanDown ^ 2)) = q11EdgeS001G005082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02AtanDown ^ 2) 4 q11EdgeS001G005082F02AtanP4 q11EdgeS001G005082F02AtanP5 q11EdgeS001G005082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_576547cac0bc4195 : q11EdgeS001G005082F02AtanP6 = N3.frac (265215647635831186978313106811330592443241489099598942714002623874204895661218979229103845898697739840755651849204843201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanP6_exact : (q11EdgeS001G005082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G005082F02AtanP6 = N3.frac (265215647635831186978313106811330592443241489099598942714002623874204895661218979229103845898697739840755651849204843201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_576547cac0bc4195
  have hBridge2 : q11EdgeS001G005082F02AtanP5 = N3.frac (3308765228177791071422057628493715692405612682607012865545834296871569462588438122942771272196345249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_98466dda8847f99f
  have hBridge3 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8952958993 : Int) * (8952958993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (80155474730339574049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F02AtanDown ^ 2) = (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanDown) := pow_two q11EdgeS001G005082F02AtanDown
  have hBridge10 : (q11EdgeS001G005082F02AtanDown ^ 2) = N3.frac (80155474730339574049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3308765228177791071422057628493715692405612682607012865545834296871569462588438122942771272196345249 : Int) * (80155474730339574049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (265215647635831186978313106811330592443241489099598942714002623874204895661218979229103845898697739840755651849204843201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F02AtanP5 * (q11EdgeS001G005082F02AtanDown ^ 2)) = N3.frac (265215647635831186978313106811330592443241489099598942714002623874204895661218979229103845898697739840755651849204843201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (265215647635831186978313106811330592443241489099598942714002623874204895661218979229103845898697739840755651849204843201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (265215647635831186978313106811330592443241489099598942714002623874204895661218979229103845898697739840755651849204843201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F02AtanP5 * (q11EdgeS001G005082F02AtanDown ^ 2)) = q11EdgeS001G005082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F02AtanDown ^ 2) 5 q11EdgeS001G005082F02AtanP5 q11EdgeS001G005082F02AtanP6 q11EdgeS001G005082F02AtanP5_exact hBridge19
def q11EdgeS001G005082F02AtanSeries : QI := ⟨((27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277 : Rat) / (4095 * 2 ^ 507)), ((27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G005082F02AtanShifted : QI := ⟨((27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277 : Rat) / (4095 * 2 ^ 507)), ((27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G005082F02AtanPositive : QI := ⟨((50872840680065449457093716504561047589876361436280460808189003532720596529457869107772329624829400064139287315979972544869765077832232850139783280138893283855543478631361 : Rat) / (78105926513671875 * 2 ^ 507)), ((50872840680095213503017279711015413392457684826411054859145019172621360116391536721364949733754581265450691076160075813069339810608475192550200998275442092680352808715327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS001G005082F02AtanValue : QI := ⟨((106825280681 : Rat) / 68719476736), ((854602245449 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_198aee5a4d12e12e : q11EdgeS001G005082F02AtanSeries.lo = N3.frac (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfa33d8c156dbc40 : q11EdgeS001G005082F02AtanSeries.hi = N3.frac (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanSeries_exact : atser q11EdgeS001G005082F02AtanRatio = q11EdgeS001G005082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082F02AtanRatio q11EdgeS001G005082F02AtanDown q11EdgeS001G005082F02AtanUp q11EdgeS001G005082F02AtanH0 q11EdgeS001G005082F02AtanP6 q11EdgeS001G005082F02AtanSeries
    q11EdgeS001G005082F02AtanDown_exact q11EdgeS001G005082F02AtanUp_exact q11EdgeS001G005082F02AtanH0_exact q11EdgeS001G005082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F02AtanDown = N3.frac (8952958993) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082F02AtanUp = N3.frac (17905917987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082F02AtanH0 = N3.frac (794274232807411109082359409014089782497656609082316239093609729028559072208233543333871349681695337167712618299322406607) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ca5c839b06f86ef
  have hBridge7 : q11EdgeS001G005082F02AtanP6 = N3.frac (265215647635831186978313106811330592443241489099598942714002623874204895661218979229103845898697739840755651849204843201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_576547cac0bc4195
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (8952958993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8952958993 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (8952958993 : Int) * (794274232807411109082359409014089782497656609082316239093609729028559072208233543333871349681695337167712618299322406607 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (7111104635521286926107013648590860381921808739709408650063071392338531099358440870435238701637781956381839835242494906038543266751 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanH0) = N3.frac (7111104635521286926107013648590860381921808739709408650063071392338531099358440870435238701637781956381839835242494906038543266751) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8952958993 : Int) * (265215647635831186978313106811330592443241489099598942714002623874204895661218979229103845898697739840755651849204843201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2374464817585534014487352825596271781910736731904965826864621618440159221334737141431485484469632096896067701138915580835547856593 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanP6) = N3.frac (2374464817585534014487352825596271781910736731904965826864621618440159221334737141431485484469632096896067701138915580835547856593) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2374464817585534014487352825596271781910736731904965826864621618440159221334737141431485484469632096896067701138915580835547856593 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2374464817585534014487352825596271781910736731904965826864621618440159221334737141431485484469632096896067701138915580835547856593 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanP6) / (13 : Rat)) = N3.frac (2374464817585534014487352825596271781910736731904965826864621618440159221334737141431485484469632096896067701138915580835547856593) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((7111104635521286926107013648590860381921808739709408650063071392338531099358440870435238701637781956381839835242494906038543266751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2374464817585534014487352825596271781910736731904965826864621618440159221334737141431485484469632096896067701138915580835547856593 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanH0) - ((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanP6) / (13 : Rat))) = N3.frac (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((7111104635521286926107013648590860381921808739709408650063071392338531099358440870435238701637781956381839835242494906038543266751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2374464817585534014487352825596271781910736731904965826864621618440159221334737141431485484469632096896067701138915580835547856593 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (27939593499554622152988029293098020453390046711228347609878814235511813363609053848301434794296058971680196279791740953677139444570610241294798349324077867 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanH0) + ((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanP6) / (13 : Rat))) = N3.frac (27939593499554622152988029293098020453390046711228347609878814235511813363609053848301434794296058971680196279791740953677139444570610241294798349324077867) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17905917987 : Int) * 549755813888 - (8952958993 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G005082F02AtanUp - q11EdgeS001G005082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((27939593499554622152988029293098020453390046711228347609878814235511813363609053848301434794296058971680196279791740953677139444570610241294798349324077867 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanH0) + ((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G005082F02AtanUp - q11EdgeS001G005082F02AtanDown)) = N3.frac (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082F02AtanSeries.lo = N3.frac (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_198aee5a4d12e12e
  have hBridge52 : q11EdgeS001G005082F02AtanSeries.hi = N3.frac (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfa33d8c156dbc40
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanH0) - ((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanP6) / (13 : Rat))) = q11EdgeS001G005082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanH0) + ((q11EdgeS001G005082F02AtanDown * q11EdgeS001G005082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G005082F02AtanUp - q11EdgeS001G005082F02AtanDown)) = q11EdgeS001G005082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_10da3a5084566d4e : q11EdgeS001G005082F02AtanShifted.lo = N3.frac (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_371a2e8bf755d9b2 : q11EdgeS001G005082F02AtanShifted.hi = N3.frac (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanShifted_exact : atanS q11EdgeS001G005082F02AtanReduced = q11EdgeS001G005082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082F02AtanReduced q11EdgeS001G005082F02AtanRatio q11EdgeS001G005082F02AtanIndex q11EdgeS001G005082F02AtanSeries q11EdgeS001G005082F02AtanShifted
    q11EdgeS001G005082F02AtanIndex_exact q11EdgeS001G005082F02AtanRatio_exact q11EdgeS001G005082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F02AtanSeries.lo = N3.frac (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_198aee5a4d12e12e
  have hBridge5 : q11EdgeS001G005082F02AtanSeries.hi = N3.frac (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfa33d8c156dbc40
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082F02AtanSeries.lo) = N3.frac (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082F02AtanSeries.hi) = N3.frac (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082F02AtanShifted.lo = N3.frac (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10da3a5084566d4e
  have hBridge17 : q11EdgeS001G005082F02AtanShifted.hi = N3.frac (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_371a2e8bf755d9b2
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082F02AtanSeries.lo) = q11EdgeS001G005082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082F02AtanSeries.hi) = q11EdgeS001G005082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a0ba3c4fba47ad57 : q11EdgeS001G005082F02AtanPositive.lo = N3.frac (50872840680065449457093716504561047589876361436280460808189003532720596529457869107772329624829400064139287315979972544869765077832232850139783280138893283855543478631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80f60db40150b5f4 : q11EdgeS001G005082F02AtanPositive.hi = N3.frac (50872840680095213503017279711015413392457684826411054859145019172621360116391536721364949733754581265450691076160075813069339810608475192550200998275442092680352808715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F02AtanPositive_exact : atanP q11EdgeS001G005082F02AtanMagnitude = q11EdgeS001G005082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082F02AtanMagnitude q11EdgeS001G005082F02AtanReduced q11EdgeS001G005082F02AtanShifted q11EdgeS001G005082F02AtanPositive
    q11EdgeS001G005082F02AtanReduced_exact q11EdgeS001G005082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F02AtanMagnitude = N3.frac (24546320436570751641581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (24546320436570751641581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24146575322920751641580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082F02AtanShifted.lo = N3.frac (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10da3a5084566d4e
  have hBridge24 : q11EdgeS001G005082F02AtanShifted.hi = N3.frac (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_371a2e8bf755d9b2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (27939593501115115355324941913643386744406039877981339479289587778330202981488191698700231207185787181158345647699393698176914849936437812145223828856458027 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50872840680065449457093716504561047589876361436280460808189003532720596529457869107772329624829400064139287315979972544869765077832232850139783280138893283855543478631361 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082F02AtanShifted.hi) = N3.frac (50872840680065449457093716504561047589876361436280460808189003532720596529457869107772329624829400064139287315979972544869765077832232850139783280138893283855543478631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (27939593499554622152986533380262941566960919678948221958656210471370713235138129136681817493986618087281094443936525085456094921918892724478871954174424277 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50872840680095213503017279711015413392457684826411054859145019172621360116391536721364949733754581265450691076160075813069339810608475192550200998275442092680352808715327 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082F02AtanShifted.lo) = N3.frac (50872840680095213503017279711015413392457684826411054859145019172621360116391536721364949733754581265450691076160075813069339810608475192550200998275442092680352808715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082F02AtanPositive.lo = N3.frac (50872840680065449457093716504561047589876361436280460808189003532720596529457869107772329624829400064139287315979972544869765077832232850139783280138893283855543478631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0ba3c4fba47ad57
  have hBridge46 : q11EdgeS001G005082F02AtanPositive.hi = N3.frac (50872840680095213503017279711015413392457684826411054859145019172621360116391536721364949733754581265450691076160075813069339810608475192550200998275442092680352808715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80f60db40150b5f4
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (50872840680065449457093716504561047589876361436280460808189003532720596529457869107772329624829400064139287315979972544869765077832232850139783280138893283855543478631361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50872840680065449457093716504561047589876361436280460808189003532720596529457869107772329624829400064139287315979972544869765077832232850139783280138893283855543478631361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082F02AtanShifted.hi) = q11EdgeS001G005082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (50872840680095213503017279711015413392457684826411054859145019172621360116391536721364949733754581265450691076160075813069339810608475192550200998275442092680352808715327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50872840680095213503017279711015413392457684826411054859145019172621360116391536721364949733754581265450691076160075813069339810608475192550200998275442092680352808715327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082F02AtanShifted.lo) = q11EdgeS001G005082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082F02AtanValue_exact : atanI q11EdgeS001G005082F02AtanArgument = q11EdgeS001G005082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082F02AtanArgument q11EdgeS001G005082F02AtanMagnitude q11EdgeS001G005082F02AtanPositive q11EdgeS001G005082F02AtanValue
    q11EdgeS001G005082F02AtanMagnitude_exact q11EdgeS001G005082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F02AtanArgument = N3.frac (24546320436570751641581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (24546320436570751641581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24546320436570751641581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082F02AtanPositive.lo = N3.frac (50872840680065449457093716504561047589876361436280460808189003532720596529457869107772329624829400064139287315979972544869765077832232850139783280138893283855543478631361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0ba3c4fba47ad57
  have hBridge10 : q11EdgeS001G005082F02AtanPositive.hi = N3.frac (50872840680095213503017279711015413392457684826411054859145019172621360116391536721364949733754581265450691076160075813069339810608475192550200998275442092680352808715327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80f60db40150b5f4
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1709204490896 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (50872840680065449457093716504561047589876361436280460808189003532720596529457869107772329624829400064139287315979972544869765077832232850139783280138893283855543478631361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1761260148254783653803410456523087374293713444987094488691716356562630229046045501727029264951424884775293200925446720008343137134473229159310884455431431109205752283136 rfl
  have hInt13 : (50872840680065449457093716504561047589876361436280460808189003532720596529457869107772329624829400064139287315979972544869765077832232850139783280138893283855543478631361 : Int) * 1099511627776 < ((1709204490896 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30964654254417826106216149622844633642129990604198331079994997882582066783349321447118163674683774147287404483406483189129217081506641723363590288587768568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS001G005082F02AtanPositive.lo) = N3.frac (1709204490896) 1099511627776 := root129_rdn_cert (1709204490896 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1709204490898 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (50872840680095213503017279711015413392457684826411054859145019172621360116391536721364949733754581265450691076160075813069339810608475192550200998275442092680352808715327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1761260328198772296445543435094909656622167580312314126607828692203295575605797857998244774972920079905070862485428076637220402826903005064747941252171564562749170122751 rfl
  have hInt17 : (50872840680095213503017279711015413392457684826411054859145019172621360116391536721364949733754581265450691076160075813069339810608475192550200998275442092680352808715327 : Int) * 1099511627776 ≤ (1709204490898 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30964654074473837463574016644272811359801536468873111442078885546941401436789569090846948164662278952157626821846501832500339815814211947458153231791028435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS001G005082F02AtanPositive.hi) = N3.frac (1709204490898) 1099511627776 := root129_rup_cert (1709204490898 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082F02AtanValue.lo = N3.frac (106825280681) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G005082F02AtanValue.hi = N3.frac (854602245449) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709204490896 : Int) * 68719476736 = (106825280681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082F02AtanPositive.lo) = q11EdgeS001G005082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709204490898 : Int) * 549755813888 = (854602245449 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082F02AtanPositive.hi) = q11EdgeS001G005082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082F02 : EV := ⟨⟨((829377844133 : Rat) / 274877906944), ((3317511376641 : Rat) / 1099511627776)⟩, ⟨((3496531675287 : Rat) / 2199023255552), ((3496531675331 : Rat) / 2199023255552)⟩, ⟨((106825280681 : Rat) / 68719476736), ((854602245449 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G005082F02AtU_exact : edge q11EdgeS001G005082F02U q11EdgeS001G005082Y = q11EdgeS001G005082F02 := by
  refine q11Edge082_exact q11EdgeS001G005082F02U q11EdgeS001G005082Y q11EdgeS001G005082F02LogArgument q11EdgeS001G005082F02AtanArgument q11EdgeS001G005082F02LogValue q11EdgeS001G005082F02AtanValue q11EdgeS001G005082F02
    q11EdgeS001G005082F02LogArgument_exact q11EdgeS001G005082F02AtanArgument_exact q11EdgeS001G005082F02LogValue_exact q11EdgeS001G005082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F02U = N3.frac (24546320436570751641581) (5006094321461720845000) := rfl
  have hBridge5 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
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
  have hInt17 : 0 < (5006094321461720845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006094321461720844999 rfl
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (24546320436570751641581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24546320436570751641581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082F02LogValue.lo = N3.frac (3496531675287) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G005082F02LogValue.hi = N3.frac (3496531675331) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496531675287 : Int) * (2199023255552 : Int) = (3496531675287 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.lo) = N3.frac (3496531675287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496531675331 : Int) * (2199023255552 : Int) = (3496531675331 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.hi) = N3.frac (3496531675331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082F02AtanValue.lo = N3.frac (106825280681) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G005082F02AtanValue.hi = N3.frac (854602245449) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496531675287 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297508419735 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297508419735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2201703566476226759184024076288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24546320436570751641581 : Int) * (1297508419735 : Int) * (2201703566476226759184024076288000 : Int) = (6369811487992770252997784085400207 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.lo) - (1 : Rat))) = N3.frac (6369811487992770252997784085400207) (2201703566476226759184024076288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537525284784235048628912128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (106825280681 : Int) * (537525284784235048628912128 : Int) = (66723256197686709993203125 : Int) * 1001218864292344169 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082F02AtanValue.lo) = N3.frac (66723256197686709993203125) (537525284784235048628912128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2201703566476226759184024076288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537525284784235048628912128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2201703566476226759184024076288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6369811487992770252997784085400207 : Int) * 537525284784235048628912128 + (66723256197686709993203125 : Int) * 2201703566476226759184024076288000) * (2201703566476226759184024076288000 : Int) = (6643109945378495017129944085400207 : Int) * 2201703566476226759184024076288000 * 537525284784235048628912128 := rfl
  have hBridge57 : ((q11EdgeS001G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F02AtanValue.lo)) = N3.frac (6643109945378495017129944085400207) (2201703566476226759184024076288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496531675331 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297508419779 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297508419779) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24546320436570751641581 : Int) * (1297508419779 : Int) * (11008517832381133795920120381440000 : Int) = (31849057441043889364198033499230599 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.hi) - (1 : Rat))) = N3.frac (31849057441043889364198033499230599) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (854602245449 : Int) * (4300202278273880389031297024 : Int) = (533786049582118281685703125 : Int) * 1001218864292344169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082F02AtanValue.hi) = N3.frac (533786049582118281685703125) (4300202278273880389031297024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31849057441043889364198033499230599 : Int) * 4300202278273880389031297024 + (533786049582118281685703125 : Int) * 11008517832381133795920120381440000) * (11008517832381133795920120381440000 : Int) = (33215549727974112165313433499230599 : Int) * 11008517832381133795920120381440000 * 4300202278273880389031297024 := rfl
  have hBridge77 : ((q11EdgeS001G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F02AtanValue.hi)) = N3.frac (33215549727974112165313433499230599) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2201703566476226759184024076288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3317511376532 : Int) * 2201703566476226759184024076288000 ≤ (6643109945378495017129944085400207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2082700195684838621012494104133632 rfl
  have hInt80 : (6643109945378495017129944085400207 : Int) * 1099511627776 < ((3317511376532 : Int)+1) * 2201703566476226759184024076288000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119003370791388138171529972154367 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F02AtanValue.lo))) = N3.frac (3317511376532) 1099511627776 := root129_rdn_cert (3317511376532 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11008517832381133795920120381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3317511376641 : Int)-1) * 11008517832381133795920120381440000 < (33215549727974112165313433499230599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10766121205189889873027244515917823 rfl
  have hInt84 : (33215549727974112165313433499230599 : Int) * 1099511627776 ≤ (3317511376641 : Int) * 11008517832381133795920120381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242396627191243922892875865522176 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F02AtanValue.hi))) = N3.frac (3317511376641) 1099511627776 := root129_rup_cert (3317511376641 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082F02.g.lo = N3.frac (829377844133) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3317511376532 : Int) * 274877906944 = (829377844133 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F02AtanValue.lo))) = q11EdgeS001G005082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082F02.g.hi = N3.frac (3317511376641) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3317511376641 : Int) * 1099511627776 = (3317511376641 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F02AtanValue.hi))) = q11EdgeS001G005082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082F02.l.lo = N3.frac (3496531675287) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496531675287 : Int) * 2199023255552 = (3496531675287 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.lo) = q11EdgeS001G005082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082F02.l.hi = N3.frac (3496531675331) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496531675331 : Int) * 2199023255552 = (3496531675331 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F02LogValue.hi) = q11EdgeS001G005082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082F02.a.lo = N3.frac (106825280681) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106825280681 : Int) * 68719476736 = (106825280681 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G005082F02AtanValue.lo = q11EdgeS001G005082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082F02.a.hi = N3.frac (854602245449) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (854602245449 : Int) * 549755813888 = (854602245449 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G005082F02AtanValue.hi = q11EdgeS001G005082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082F02_exact : edge (q11EdgeS001G005082X + frequencyEdge 2) q11EdgeS001G005082Y = q11EdgeS001G005082F02 := by
  rw [q11EdgeS001G005082F02U_exact]
  exact q11EdgeS001G005082F02AtU_exact

end Li2Lean.P0.Q11Data
end
