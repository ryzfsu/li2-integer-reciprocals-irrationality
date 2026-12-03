/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G024.Coordinates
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
def q11EdgeS002G024082F01U : Rat := ((195755426262317316701 : Rat) / 50322585762570245000)
def q11EdgeS002G024082F01LogArgument : Rat := ((38404770511016283314997713893212733523401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082F01AtanArgument : Rat := ((195755426262317316701 : Rat) / 9196934265000000000)
theorem q11EdgeS002G024082F01U_exact : q11EdgeS002G024082X + frequencyEdge 1 = q11EdgeS002G024082F01U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 2 + (3 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (195755426262317316701 : Int) * 50322585762570245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G024082X + frequencyEdge 1) = N3.frac (195755426262317316701) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082F01U = N3.frac (195755426262317316701) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (195755426262317316701 : Int) * 50322585762570245000 = (195755426262317316701 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X + frequencyEdge 1) = q11EdgeS002G024082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082F01LogArgument_exact : q11EdgeS002G024082F01U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082F01LogArgument := by
  have hBridge1 : q11EdgeS002G024082F01U = N3.frac (195755426262317316701) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (195755426262317316701 : Int) * (195755426262317316701 : Int) * (2532362637831237526480028559360025000000 : Int) = (38320186911141552224772713893212733523401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082F01U * q11EdgeS002G024082F01U) = N3.frac (38320186911141552224772713893212733523401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01U ^ 2) = (q11EdgeS002G024082F01U * q11EdgeS002G024082F01U) := pow_two q11EdgeS002G024082F01U
  have hBridge8 : (q11EdgeS002G024082F01U ^ 2) = N3.frac (38320186911141552224772713893212733523401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt10 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1839386853000000 : Int) * (1839386853000000 : Int) * (101294505513249501059201142374401 : Int) = (3383343994989243609000000000000 : Int) * 10064517152514049 * 10064517152514049 := rfl
  have hBridge14 : (q11EdgeS002G024082Y * q11EdgeS002G024082Y) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G024082Y ^ 2) = (q11EdgeS002G024082Y * q11EdgeS002G024082Y) := pow_two q11EdgeS002G024082Y
  have hBridge16 : (q11EdgeS002G024082Y ^ 2) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := hBridge15.trans hBridge14
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((38320186911141552224772713893212733523401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (38404770511016283314997713893212733523401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082F01U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (38404770511016283314997713893212733523401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082F01LogArgument = N3.frac (38404770511016283314997713893212733523401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38404770511016283314997713893212733523401 : Int) * 2532362637831237526480028559360025000000 = (38404770511016283314997713893212733523401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082F01U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082F01AtanArgument_exact : q11EdgeS002G024082F01U / q11EdgeS002G024082Y = q11EdgeS002G024082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G024082F01U = N3.frac (195755426262317316701) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (195755426262317316701 : Int) * 10064517152514049 * (9196934265000000000 : Int) = (195755426262317316701 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082F01U / q11EdgeS002G024082Y) = N3.frac (195755426262317316701) (9196934265000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082F01AtanArgument = N3.frac (195755426262317316701) (9196934265000000000) := rfl
  have hInt10 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195755426262317316701 : Int) * 9196934265000000000 = (195755426262317316701 : Int) * 9196934265000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082F01U / q11EdgeS002G024082Y) = q11EdgeS002G024082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082F01LogK : Int := 4
def q11EdgeS002G024082F01LogDown : Rat := ((260542832043 : Rat) / 274877906944)
def q11EdgeS002G024082F01LogUp : Rat := ((1042171328173 : Rat) / 1099511627776)
def q11EdgeS002G024082F01LogY : Rat := ((-14335074901 : Rat) / 535420738987)
theorem q11EdgeS002G024082F01LogK_exact : logRed q11EdgeS002G024082F01LogArgument = q11EdgeS002G024082F01LogK := by
  have hBridge1 : q11EdgeS002G024082F01LogArgument = N3.frac (38404770511016283314997713893212733523401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-323287147793048063135162967819439963399 : Int) * 38404770511016283314997713893212733523401 + (4902839954543836770333270836951827626230 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082F01LogArgument.num = (38404770511016283314997713893212733523401 : Int) ∧ q11EdgeS002G024082F01LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (-323287147793048063135162967819439963399) (4902839954543836770333270836951827626230) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 38404770511016283314997713893212733523401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38404770511016283314997713893212733523401 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38404770511016283314997713893212733523401 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40517802205299800423680456949760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38404770511016283314997713893212733523401 : Int) * 1 * (40517802205299800423680456949760400000000 : Int) = (38404770511016283314997713893212733523401 : Int) * 2532362637831237526480028559360025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082F01LogArgument / pow2z (4 : Int)) = N3.frac (38404770511016283314997713893212733523401) (40517802205299800423680456949760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40517802205299800423680456949760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40517802205299800423680456949760399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (38404770511016283314997713893212733523401 : Int) * 3 ≤ (4 : Int) * 40517802205299800423680456949760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46856897288150351749728686119403399429797 rfl
  have hBridge42 : (q11EdgeS002G024082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40517802205299800423680456949760400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40517802205299800423680456949760399999999 rfl
  have hInt45 : (2 : Int) * 40517802205299800423680456949760400000000 ≤ (38404770511016283314997713893212733523401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34178707122449249097632227780117400570203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 130 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G024082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38404770511016283314997713893212733523401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G024082F01LogDown_exact : rdn (q11EdgeS002G024082F01LogArgument / pow2z q11EdgeS002G024082F01LogK) = q11EdgeS002G024082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G024082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F01LogArgument = N3.frac (38404770511016283314997713893212733523401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40517802205299800423680456949760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38404770511016283314997713893212733523401 : Int) * 1 * (40517802205299800423680456949760400000000 : Int) = (38404770511016283314997713893212733523401 : Int) * 2532362637831237526480028559360025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F01LogArgument / pow2z q11EdgeS002G024082F01LogK) = N3.frac (38404770511016283314997713893212733523401) (40517802205299800423680456949760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40517802205299800423680456949760400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1042171328172 : Int) * 40517802205299800423680456949760400000000 ≤ (38404770511016283314997713893212733523401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23553382721135616593398929395168497586176 rfl
  have hInt18 : (38404770511016283314997713893212733523401 : Int) * 1099511627776 < ((1042171328172 : Int)+1) * 40517802205299800423680456949760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16964419484164183830281527554591902413823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082F01LogArgument / pow2z q11EdgeS002G024082F01LogK)) = N3.frac (1042171328172) 1099511627776 := root129_rdn_cert (1042171328172 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082F01LogDown = N3.frac (260542832043) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042171328172 : Int) * 274877906944 = (260542832043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082F01LogArgument / pow2z q11EdgeS002G024082F01LogK)) = q11EdgeS002G024082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082F01LogUp_exact : rup (q11EdgeS002G024082F01LogArgument / pow2z q11EdgeS002G024082F01LogK) = q11EdgeS002G024082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G024082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F01LogArgument = N3.frac (38404770511016283314997713893212733523401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40517802205299800423680456949760400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38404770511016283314997713893212733523401 : Int) * 1 * (40517802205299800423680456949760400000000 : Int) = (38404770511016283314997713893212733523401 : Int) * 2532362637831237526480028559360025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F01LogArgument / pow2z q11EdgeS002G024082F01LogK) = N3.frac (38404770511016283314997713893212733523401) (40517802205299800423680456949760400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40517802205299800423680456949760400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1042171328173 : Int)-1) * 40517802205299800423680456949760400000000 < (38404770511016283314997713893212733523401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23553382721135616593398929395168497586175 rfl
  have hInt18 : (38404770511016283314997713893212733523401 : Int) * 1099511627776 ≤ (1042171328173 : Int) * 40517802205299800423680456949760400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16964419484164183830281527554591902413824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082F01LogArgument / pow2z q11EdgeS002G024082F01LogK)) = N3.frac (1042171328173) 1099511627776 := root129_rup_cert (1042171328173 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082F01LogUp = N3.frac (1042171328173) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042171328173 : Int) * 1099511627776 = (1042171328173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082F01LogArgument / pow2z q11EdgeS002G024082F01LogK)) = q11EdgeS002G024082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082F01LogY_exact : logCoordinate q11EdgeS002G024082F01LogDown = q11EdgeS002G024082F01LogY := by
  have hBridge1 : q11EdgeS002G024082F01LogDown = N3.frac (260542832043) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((260542832043 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-14335074901 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082F01LogDown - (1 : Rat)) = N3.frac (-14335074901) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((260542832043 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (535420738987 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082F01LogDown + (1 : Rat)) = N3.frac (535420738987) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14335074901 : Int) * 274877906944 * (535420738987 : Int) = (-14335074901 : Int) * 274877906944 * (535420738987 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082F01LogDown - (1 : Rat)) / (q11EdgeS002G024082F01LogDown + (1 : Rat))) = N3.frac (-14335074901) (535420738987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082F01LogDown = ((q11EdgeS002G024082F01LogDown - (1 : Rat)) / (q11EdgeS002G024082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082F01LogDown = N3.frac (-14335074901) (535420738987) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt23 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14335074901 : Int) * 535420738987 = (-14335074901 : Int) * 535420738987 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082F01LogDown = q11EdgeS002G024082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082F01LogH0 : Rat := ((958651801569508081710589517948729434739335454194440706731255921582722379115589575798469174733449748487988692140088783636 : Rat) / 958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255)
def q11EdgeS002G024082F01LogH1 : Rat := ((1114890716454752280315505862643094276814146919216460780432098097109604090337605335868734634924581 : Rat) / 3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895)
def q11EdgeS002G024082F01LogH2 : Rat := ((2333612600923591569489417499224806976160342986195102563883621060675718816 : Rat) / 11662088525360220512917751261473838245014661337809442830323426105599080455)
def q11EdgeS002G024082F01LogH3 : Rat := ((8140632624087287344072705199672304040002533226815 : Rat) / 56952657161883962159761311126496179122479109716773)
def q11EdgeS002G024082F01LogH4 : Rat := ((3155278494462992521086068 : Rat) / 28380861406001132996830731)
def q11EdgeS002G024082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082F01LogP1 : Rat := ((205494372417280159801 : Rat) / 286675367737385181786169)
def q11EdgeS002G024082F01LogP2 : Rat := ((42227937095171832946855011707548096359601 : Rat) / 82182766467365024761560333515867502341239696561)
def q11EdgeS002G024082F01LogP3 : Rat := ((8677603431848720382642758203512979746915089192399651640599401 : Rat) / 23559774798707516187712628811058259080837699672342308748128133546664809)
def q11EdgeS002G024082F01LogP4 : Rat := ((1783198671313789340766313351505283976798335059286558541886438283317221868704879201 : Rat) / 6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721)
def q11EdgeS002G024082F01LogP5 : Rat := ((366437291856954982043816451652611264607601215387968145496025287756745103551510058493900605901681199001 : Rat) / 1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849)
def q11EdgeS002G024082F01LogP6 : Rat := ((75300801320432689570481189156128528510179257216979781131083512968970674303864134747485780683379173947381776785694561558801 : Rat) / 555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481)
theorem q11EdgeS002G024082F01LogH6_exact : hsum (q11EdgeS002G024082F01LogY ^ 2) 6 0 = q11EdgeS002G024082F01LogH6 := by
  have hBridge1 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt2 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge6 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge8 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082F01LogH5_exact : hsum (q11EdgeS002G024082F01LogY ^ 2) 5 1 = q11EdgeS002G024082F01LogH5 := by
  have hBridge1 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt2 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge6 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge8 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (205494372417280159801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 286675367737385181786169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH6)) = q11EdgeS002G024082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 5 0 q11EdgeS002G024082F01LogH6 q11EdgeS002G024082F01LogH5 q11EdgeS002G024082F01LogH6_exact hBridge32
theorem q11EdgeS002G024082F01LogH4_exact : hsum (q11EdgeS002G024082F01LogY ^ 2) 4 2 = q11EdgeS002G024082F01LogH4 := by
  have hBridge1 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt2 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge6 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge8 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F01LogH4 = N3.frac (3155278494462992521086068) (28380861406001132996830731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3153429045111236999647859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (205494372417280159801 : Int) * (1 : Int) * (3153429045111236999647859 : Int) = (205494372417280159801 : Int) * 286675367737385181786169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH5) = N3.frac (205494372417280159801) (3153429045111236999647859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3153429045111236999647859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28380861406001132996830731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3153429045111236999647859 + (205494372417280159801 : Int) * 9) * (28380861406001132996830731 : Int) = (3155278494462992521086068 : Int) * 9 * 3153429045111236999647859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH5)) = N3.frac (3155278494462992521086068) (28380861406001132996830731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28380861406001132996830731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28380861406001132996830731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3155278494462992521086068 : Int) * 28380861406001132996830731 = (3155278494462992521086068 : Int) * 28380861406001132996830731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH5)) = q11EdgeS002G024082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 4 1 q11EdgeS002G024082F01LogH5 q11EdgeS002G024082F01LogH4 q11EdgeS002G024082F01LogH5_exact hBridge32
theorem q11EdgeS002G024082F01LogH3_exact : hsum (q11EdgeS002G024082F01LogY ^ 2) 3 3 = q11EdgeS002G024082F01LogH3 := by
  have hBridge1 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt2 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge6 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge8 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F01LogH3 = N3.frac (8140632624087287344072705199672304040002533226815) (56952657161883962159761311126496179122479109716773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F01LogH4 = N3.frac (3155278494462992521086068) (28380861406001132996830731) := rfl
  have hInt19 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28380861406001132996830731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8136093880269137451394473018070882731782729959539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (205494372417280159801 : Int) * (3155278494462992521086068 : Int) * (8136093880269137451394473018070882731782729959539 : Int) = (648391974021413239747454514488758317114752468 : Int) * 286675367737385181786169 * 28380861406001132996830731 := rfl
  have hBridge23 : ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH4) = N3.frac (648391974021413239747454514488758317114752468) (8136093880269137451394473018070882731782729959539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8136093880269137451394473018070882731782729959539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56952657161883962159761311126496179122479109716773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8136093880269137451394473018070882731782729959539 + (648391974021413239747454514488758317114752468 : Int) * 7) * (56952657161883962159761311126496179122479109716773 : Int) = (8140632624087287344072705199672304040002533226815 : Int) * 7 * 8136093880269137451394473018070882731782729959539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH4)) = N3.frac (8140632624087287344072705199672304040002533226815) (56952657161883962159761311126496179122479109716773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56952657161883962159761311126496179122479109716773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56952657161883962159761311126496179122479109716773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8140632624087287344072705199672304040002533226815 : Int) * 56952657161883962159761311126496179122479109716773 = (8140632624087287344072705199672304040002533226815 : Int) * 56952657161883962159761311126496179122479109716773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH4)) = q11EdgeS002G024082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 3 2 q11EdgeS002G024082F01LogH4 q11EdgeS002G024082F01LogH3 q11EdgeS002G024082F01LogH4_exact hBridge32
theorem q11EdgeS002G024082F01LogH2_exact : hsum (q11EdgeS002G024082F01LogY ^ 2) 2 4 = q11EdgeS002G024082F01LogH2 := by
  have hBridge1 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt2 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge6 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge8 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F01LogH2 = N3.frac (2333612600923591569489417499224806976160342986195102563883621060675718816) (11662088525360220512917751261473838245014661337809442830323426105599080455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F01LogH3 = N3.frac (8140632624087287344072705199672304040002533226815) (56952657161883962159761311126496179122479109716773) := rfl
  have hInt19 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56952657161883962159761311126496179122479109716773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2332417705072044102583550252294767649002932267561888566064685221119816091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (205494372417280159801 : Int) * (8140632624087287344072705199672304040002533226815 : Int) * (2332417705072044102583550252294767649002932267561888566064685221119816091 : Int) = (238979170309493381173449386007865431482143726642799563787167911180545 : Int) * 286675367737385181786169 * 56952657161883962159761311126496179122479109716773 := rfl
  have hBridge23 : ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH3) = N3.frac (238979170309493381173449386007865431482143726642799563787167911180545) (2332417705072044102583550252294767649002932267561888566064685221119816091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2332417705072044102583550252294767649002932267561888566064685221119816091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11662088525360220512917751261473838245014661337809442830323426105599080455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2332417705072044102583550252294767649002932267561888566064685221119816091 + (238979170309493381173449386007865431482143726642799563787167911180545 : Int) * 5) * (11662088525360220512917751261473838245014661337809442830323426105599080455 : Int) = (2333612600923591569489417499224806976160342986195102563883621060675718816 : Int) * 5 * 2332417705072044102583550252294767649002932267561888566064685221119816091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH3)) = N3.frac (2333612600923591569489417499224806976160342986195102563883621060675718816) (11662088525360220512917751261473838245014661337809442830323426105599080455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11662088525360220512917751261473838245014661337809442830323426105599080455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11662088525360220512917751261473838245014661337809442830323426105599080455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2333612600923591569489417499224806976160342986195102563883621060675718816 : Int) * 11662088525360220512917751261473838245014661337809442830323426105599080455 = (2333612600923591569489417499224806976160342986195102563883621060675718816 : Int) * 11662088525360220512917751261473838245014661337809442830323426105599080455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH3)) = q11EdgeS002G024082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 2 3 q11EdgeS002G024082F01LogH3 q11EdgeS002G024082F01LogH2 q11EdgeS002G024082F01LogH3_exact hBridge32
theorem q11EdgeS002G024082F01LogH1_exact : hsum (q11EdgeS002G024082F01LogY ^ 2) 1 5 = q11EdgeS002G024082F01LogH1 := by
  have hBridge1 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt2 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge6 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge8 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F01LogH1 = N3.frac (1114890716454752280315505862643094276814146919216460780432098097109604090337605335868734634924581) (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F01LogH2 = N3.frac (2333612600923591569489417499224806976160342986195102563883621060675718816) (11662088525360220512917751261473838245014661337809442830323426105599080455) := rfl
  have hInt19 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11662088525360220512917751261473838245014661337809442830323426105599080455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (205494372417280159801 : Int) * (2333612600923591569489417499224806976160342986195102563883621060675718816 : Int) * (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 : Int) = (479544256891850308583745739956412726442221901888334789519316525770472941107796616581022515616 : Int) * 286675367737385181786169 * 11662088525360220512917751261473838245014661337809442830323426105599080455 := rfl
  have hBridge23 : ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH2) = N3.frac (479544256891850308583745739956412726442221901888334789519316525770472941107796616581022515616) (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 + (479544256891850308583745739956412726442221901888334789519316525770472941107796616581022515616 : Int) * 3) * (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 : Int) = (1114890716454752280315505862643094276814146919216460780432098097109604090337605335868734634924581 : Int) * 3 * 3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH2)) = N3.frac (1114890716454752280315505862643094276814146919216460780432098097109604090337605335868734634924581) (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1114890716454752280315505862643094276814146919216460780432098097109604090337605335868734634924581 : Int) * 3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 = (1114890716454752280315505862643094276814146919216460780432098097109604090337605335868734634924581 : Int) * 3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH2)) = q11EdgeS002G024082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 1 4 q11EdgeS002G024082F01LogH2 q11EdgeS002G024082F01LogH1 q11EdgeS002G024082F01LogH2_exact hBridge32
theorem q11EdgeS002G024082F01LogH0_exact : hsum (q11EdgeS002G024082F01LogY ^ 2) 0 6 = q11EdgeS002G024082F01LogH0 := by
  have hBridge1 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt2 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge6 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge8 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F01LogH0 = N3.frac (958651801569508081710589517948729434739335454194440706731255921582722379115589575798469174733449748487988692140088783636) (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F01LogH1 = N3.frac (1114890716454752280315505862643094276814146919216460780432098097109604090337605335868734634924581) (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895) := rfl
  have hInt19 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (205494372417280159801 : Int) * (1114890716454752280315505862643094276814146919216460780432098097109604090337605335868734634924581 : Int) * (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 : Int) = (229103768091721162581893250822084351612580017938237095765660479276288175504161087506113892829451905579124555262968381 : Int) * 286675367737385181786169 * 3343233516593581290020766350709413592263114091943717336927736341751500852189492617756460837226895 := rfl
  have hBridge23 : ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH1) = N3.frac (229103768091721162581893250822084351612580017938237095765660479276288175504161087506113892829451905579124555262968381) (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 + (229103768091721162581893250822084351612580017938237095765660479276288175504161087506113892829451905579124555262968381 : Int) * 1) * (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 : Int) = (958651801569508081710589517948729434739335454194440706731255921582722379115589575798469174733449748487988692140088783636 : Int) * 1 * 958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH1)) = N3.frac (958651801569508081710589517948729434739335454194440706731255921582722379115589575798469174733449748487988692140088783636) (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (958651801569508081710589517948729434739335454194440706731255921582722379115589575798469174733449748487988692140088783636 : Int) * 958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 = (958651801569508081710589517948729434739335454194440706731255921582722379115589575798469174733449748487988692140088783636 : Int) * 958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082F01LogY ^ 2) * q11EdgeS002G024082F01LogH1)) = q11EdgeS002G024082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 0 5 q11EdgeS002G024082F01LogH1 q11EdgeS002G024082F01LogH0 q11EdgeS002G024082F01LogH1_exact hBridge32
theorem q11EdgeS002G024082F01LogP0_exact : (q11EdgeS002G024082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082F01LogP0 := by
  have hBridge1 : q11EdgeS002G024082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082F01LogP1_exact : (q11EdgeS002G024082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082F01LogP1 := by
  have hBridge1 : q11EdgeS002G024082F01LogP1 = N3.frac (205494372417280159801) (286675367737385181786169) := rfl
  have hBridge2 : q11EdgeS002G024082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt4 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge8 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge10 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (205494372417280159801 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 1 * 286675367737385181786169 := rfl
  have hBridge15 : (q11EdgeS002G024082F01LogP0 * (q11EdgeS002G024082F01LogY ^ 2)) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205494372417280159801 : Int) * 286675367737385181786169 = (205494372417280159801 : Int) * 286675367737385181786169 := rfl
  have hBridge19 : (q11EdgeS002G024082F01LogP0 * (q11EdgeS002G024082F01LogY ^ 2)) = q11EdgeS002G024082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 0 q11EdgeS002G024082F01LogP0 q11EdgeS002G024082F01LogP1 q11EdgeS002G024082F01LogP0_exact hBridge19
theorem q11EdgeS002G024082F01LogP2_exact : (q11EdgeS002G024082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082F01LogP2 := by
  have hBridge1 : q11EdgeS002G024082F01LogP2 = N3.frac (42227937095171832946855011707548096359601) (82182766467365024761560333515867502341239696561) := rfl
  have hBridge2 : q11EdgeS002G024082F01LogP1 = N3.frac (205494372417280159801) (286675367737385181786169) := rfl
  have hBridge3 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt4 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge8 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge10 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge9.trans hBridge8
  have hInt11 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82182766467365024761560333515867502341239696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (205494372417280159801 : Int) * (205494372417280159801 : Int) * (82182766467365024761560333515867502341239696561 : Int) = (42227937095171832946855011707548096359601 : Int) * 286675367737385181786169 * 286675367737385181786169 := rfl
  have hBridge15 : (q11EdgeS002G024082F01LogP1 * (q11EdgeS002G024082F01LogY ^ 2)) = N3.frac (42227937095171832946855011707548096359601) (82182766467365024761560333515867502341239696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82182766467365024761560333515867502341239696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82182766467365024761560333515867502341239696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42227937095171832946855011707548096359601 : Int) * 82182766467365024761560333515867502341239696561 = (42227937095171832946855011707548096359601 : Int) * 82182766467365024761560333515867502341239696561 := rfl
  have hBridge19 : (q11EdgeS002G024082F01LogP1 * (q11EdgeS002G024082F01LogY ^ 2)) = q11EdgeS002G024082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 1 q11EdgeS002G024082F01LogP1 q11EdgeS002G024082F01LogP2 q11EdgeS002G024082F01LogP1_exact hBridge19
theorem q11EdgeS002G024082F01LogP3_exact : (q11EdgeS002G024082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082F01LogP3 := by
  have hBridge1 : q11EdgeS002G024082F01LogP3 = N3.frac (8677603431848720382642758203512979746915089192399651640599401) (23559774798707516187712628811058259080837699672342308748128133546664809) := rfl
  have hBridge2 : q11EdgeS002G024082F01LogP2 = N3.frac (42227937095171832946855011707548096359601) (82182766467365024761560333515867502341239696561) := rfl
  have hBridge3 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt4 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge8 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge10 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge9.trans hBridge8
  have hInt11 : (82182766467365024761560333515867502341239696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23559774798707516187712628811058259080837699672342308748128133546664809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42227937095171832946855011707548096359601 : Int) * (205494372417280159801 : Int) * (23559774798707516187712628811058259080837699672342308748128133546664809 : Int) = (8677603431848720382642758203512979746915089192399651640599401 : Int) * 82182766467365024761560333515867502341239696561 * 286675367737385181786169 := rfl
  have hBridge15 : (q11EdgeS002G024082F01LogP2 * (q11EdgeS002G024082F01LogY ^ 2)) = N3.frac (8677603431848720382642758203512979746915089192399651640599401) (23559774798707516187712628811058259080837699672342308748128133546664809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23559774798707516187712628811058259080837699672342308748128133546664809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23559774798707516187712628811058259080837699672342308748128133546664809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8677603431848720382642758203512979746915089192399651640599401 : Int) * 23559774798707516187712628811058259080837699672342308748128133546664809 = (8677603431848720382642758203512979746915089192399651640599401 : Int) * 23559774798707516187712628811058259080837699672342308748128133546664809 := rfl
  have hBridge19 : (q11EdgeS002G024082F01LogP2 * (q11EdgeS002G024082F01LogY ^ 2)) = q11EdgeS002G024082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 2 q11EdgeS002G024082F01LogP2 q11EdgeS002G024082F01LogP3 q11EdgeS002G024082F01LogP2_exact hBridge19
theorem q11EdgeS002G024082F01LogP4_exact : (q11EdgeS002G024082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082F01LogP4 := by
  have hBridge1 : q11EdgeS002G024082F01LogP4 = N3.frac (1783198671313789340766313351505283976798335059286558541886438283317221868704879201) (6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721) := rfl
  have hBridge2 : q11EdgeS002G024082F01LogP3 = N3.frac (8677603431848720382642758203512979746915089192399651640599401) (23559774798707516187712628811058259080837699672342308748128133546664809) := rfl
  have hBridge3 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt4 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge8 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge10 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge9.trans hBridge8
  have hInt11 : (23559774798707516187712628811058259080837699672342308748128133546664809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8677603431848720382642758203512979746915089192399651640599401 : Int) * (205494372417280159801 : Int) * (6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721 : Int) = (1783198671313789340766313351505283976798335059286558541886438283317221868704879201 : Int) * 23559774798707516187712628811058259080837699672342308748128133546664809 * 286675367737385181786169 := rfl
  have hBridge15 : (q11EdgeS002G024082F01LogP3 * (q11EdgeS002G024082F01LogY ^ 2)) = N3.frac (1783198671313789340766313351505283976798335059286558541886438283317221868704879201) (6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1783198671313789340766313351505283976798335059286558541886438283317221868704879201 : Int) * 6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721 = (1783198671313789340766313351505283976798335059286558541886438283317221868704879201 : Int) * 6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721 := rfl
  have hBridge19 : (q11EdgeS002G024082F01LogP3 * (q11EdgeS002G024082F01LogY ^ 2)) = q11EdgeS002G024082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 3 q11EdgeS002G024082F01LogP3 q11EdgeS002G024082F01LogP4 q11EdgeS002G024082F01LogP3_exact hBridge19
theorem q11EdgeS002G024082F01LogP5_exact : (q11EdgeS002G024082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082F01LogP5 := by
  have hBridge1 : q11EdgeS002G024082F01LogP5 = N3.frac (366437291856954982043816451652611264607601215387968145496025287756745103551510058493900605901681199001) (1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849) := rfl
  have hBridge2 : q11EdgeS002G024082F01LogP4 = N3.frac (1783198671313789340766313351505283976798335059286558541886438283317221868704879201) (6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721) := rfl
  have hBridge3 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt4 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge8 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge10 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge9.trans hBridge8
  have hInt11 : (6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1783198671313789340766313351505283976798335059286558541886438283317221868704879201 : Int) * (205494372417280159801 : Int) * (1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849 : Int) = (366437291856954982043816451652611264607601215387968145496025287756745103551510058493900605901681199001 : Int) * 6754007104229457151557103738806896145986089074633772397833810791417173438766651753043355226721 * 286675367737385181786169 := rfl
  have hBridge15 : (q11EdgeS002G024082F01LogP4 * (q11EdgeS002G024082F01LogY ^ 2)) = N3.frac (366437291856954982043816451652611264607601215387968145496025287756745103551510058493900605901681199001) (1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366437291856954982043816451652611264607601215387968145496025287756745103551510058493900605901681199001 : Int) * 1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849 = (366437291856954982043816451652611264607601215387968145496025287756745103551510058493900605901681199001 : Int) * 1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849 := rfl
  have hBridge19 : (q11EdgeS002G024082F01LogP4 * (q11EdgeS002G024082F01LogY ^ 2)) = q11EdgeS002G024082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 4 q11EdgeS002G024082F01LogP4 q11EdgeS002G024082F01LogP5 q11EdgeS002G024082F01LogP4_exact hBridge19
theorem q11EdgeS002G024082F01LogP6_exact : (q11EdgeS002G024082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082F01LogP6 := by
  have hBridge1 : q11EdgeS002G024082F01LogP6 = N3.frac (75300801320432689570481189156128528510179257216979781131083512968970674303864134747485780683379173947381776785694561558801) (555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481) := rfl
  have hBridge2 : q11EdgeS002G024082F01LogP5 = N3.frac (366437291856954982043816451652611264607601215387968145496025287756745103551510058493900605901681199001) (1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849) := rfl
  have hBridge3 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hInt4 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge8 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge10 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge9.trans hBridge8
  have hInt11 : (1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (366437291856954982043816451652611264607601215387968145496025287756745103551510058493900605901681199001 : Int) * (205494372417280159801 : Int) * (555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481 : Int) = (75300801320432689570481189156128528510179257216979781131083512968970674303864134747485780683379173947381776785694561558801 : Int) * 1936207470305891637470722474137186566439844190255560544718162143643325436242596797395884971395192518348302156737021849 * 286675367737385181786169 := rfl
  have hBridge15 : (q11EdgeS002G024082F01LogP5 * (q11EdgeS002G024082F01LogY ^ 2)) = N3.frac (75300801320432689570481189156128528510179257216979781131083512968970674303864134747485780683379173947381776785694561558801) (555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75300801320432689570481189156128528510179257216979781131083512968970674303864134747485780683379173947381776785694561558801 : Int) * 555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481 = (75300801320432689570481189156128528510179257216979781131083512968970674303864134747485780683379173947381776785694561558801 : Int) * 555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481 := rfl
  have hBridge19 : (q11EdgeS002G024082F01LogP5 * (q11EdgeS002G024082F01LogY ^ 2)) = q11EdgeS002G024082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01LogY ^ 2) 5 q11EdgeS002G024082F01LogP5 q11EdgeS002G024082F01LogP6 q11EdgeS002G024082F01LogP5_exact hBridge19
def q11EdgeS002G024082F01LogPositive : QI := ⟨((2989603966593 : Rat) / 1099511627776), ((2989603966595 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082F01LogPositive_exact : logPos q11EdgeS002G024082F01LogArgument q11EdgeS002G024082F01LogK = q11EdgeS002G024082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082F01LogArgument q11EdgeS002G024082F01LogK q11EdgeS002G024082F01LogDown q11EdgeS002G024082F01LogUp q11EdgeS002G024082F01LogY q11EdgeS002G024082F01LogH0 q11EdgeS002G024082F01LogP6 q11EdgeS002G024082F01LogPositive
    q11EdgeS002G024082F01LogDown_exact q11EdgeS002G024082F01LogUp_exact q11EdgeS002G024082F01LogY_exact q11EdgeS002G024082F01LogH0_exact q11EdgeS002G024082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F01LogDown = N3.frac (260542832043) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G024082F01LogUp = N3.frac (1042171328173) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082F01LogY = N3.frac (-14335074901) (535420738987) := rfl
  have hBridge7 : q11EdgeS002G024082F01LogH0 = N3.frac (958651801569508081710589517948729434739335454194440706731255921582722379115589575798469174733449748487988692140088783636) (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255) := rfl
  have hBridge8 : q11EdgeS002G024082F01LogP6 = N3.frac (75300801320432689570481189156128528510179257216979781131083512968970674303864134747485780683379173947381776785694561558801) (555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (260542832043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260542832042 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (535420738987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535420738986 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14335074901 : Int) * 1 < (0 : Int) * 535420738987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14335074900 rfl
  have hBridge16 : q11EdgeS002G024082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G024082F01LogY) = N3.frac (14335074901) (535420738987) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14335074901) (535420738987))
  have hInt18 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14335074901 : Int) * (958651801569508081710589517948729434739335454194440706731255921582722379115589575798469174733449748487988692140088783636 : Int) * (513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685 : Int) = (-13742345379477487709046128944660520324771765146842162148795928513688107772110894705845872500943658854694929400669202698212043120036 : Int) * 535420738987 * 958422697801416360548007624697907350387722874176502469635490261103446090940085414710963060840620296582409567584825815255 := rfl
  have hBridge22 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0) = N3.frac (-13742345379477487709046128944660520324771765146842162148795928513688107772110894705845872500943658854694929400669202698212043120036) (513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13742345379477487709046128944660520324771765146842162148795928513688107772110894705845872500943658854694929400669202698212043120036 : Int) * (513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685 : Int) = (-27484690758954975418092257889321040649543530293684324297591857027376215544221789411691745001887317709389858801338405396424086240072 : Int) * 1 * 513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0)) = N3.frac (-27484690758954975418092257889321040649543530293684324297591857027376215544221789411691745001887317709389858801338405396424086240072) (513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297192235522240747996938321802454725440203182374534428823919693226343058691309979613066053809372249319544122282631638699078717974623338971705026622374747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14335074901 : Int) * (75300801320432689570481189156128528510179257216979781131083512968970674303864134747485780683379173947381776785694561558801 : Int) * (297192235522240747996938321802454725440203182374534428823919693226343058691309979613066053809372249319544122282631638699078717974623338971705026622374747 : Int) = (1079442627033722306721729365164651439376333593141949971516668657696399505018368405332765387528699424319225603065394565253767650753701 : Int) * 535420738987 * 555062988565813784901398638214073563812749768559301502542639859826941400693595878478070682707692367132503104358372974894679166785607399006481 := rfl
  have hBridge32 : ((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) = N3.frac (1079442627033722306721729365164651439376333593141949971516668657696399505018368405332765387528699424319225603065394565253767650753701) (297192235522240747996938321802454725440203182374534428823919693226343058691309979613066053809372249319544122282631638699078717974623338971705026622374747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (535420738987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14335074901 : Int) * (-14335074901 : Int) * (286675367737385181786169 : Int) = (205494372417280159801 : Int) * 535420738987 * 535420738987 := rfl
  have hBridge37 : (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) = N3.frac (205494372417280159801) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G024082F01LogY ^ 2) = (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogY) := pow_two q11EdgeS002G024082F01LogY
  have hBridge39 : (q11EdgeS002G024082F01LogY ^ 2) = N3.frac (205494372417280159801) (286675367737385181786169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 286675367737385181786169 - (205494372417280159801 : Int) * 1) * (286675367737385181786169 : Int) = (286469873364967901626368 : Int) * 1 * 286675367737385181786169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2)) = N3.frac (286469873364967901626368) (286675367737385181786169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (297192235522240747996938321802454725440203182374534428823919693226343058691309979613066053809372249319544122282631638699078717974623338971705026622374747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (286675367737385181786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (296979202458368036695787238347755589106877543089629130988616611793776103941795356106672858201933546134376262458743951467269633623727433104450301548560384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (286469873364967901626368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1079442627033722306721729365164651439376333593141949971516668657696399505018368405332765387528699424319225603065394565253767650753701 : Int) * 286675367737385181786169 * (296979202458368036695787238347755589106877543089629130988616611793776103941795356106672858201933546134376262458743951467269633623727433104450301548560384 : Int) = (1079442627033722306721729365164651439376333593141949971516668657696399505018368405332765387528699424319225603065394565253767650753701 : Int) * 297192235522240747996938321802454725440203182374534428823919693226343058691309979613066053809372249319544122282631638699078717974623338971705026622374747 * (286469873364967901626368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2))) = N3.frac (1079442627033722306721729365164651439376333593141949971516668657696399505018368405332765387528699424319225603065394565253767650753701) (296979202458368036695787238347755589106877543089629130988616611793776103941795356106672858201933546134376262458743951467269633623727433104450301548560384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (296979202458368036695787238347755589106877543089629130988616611793776103941795356106672858201933546134376262458743951467269633623727433104450301548560384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (148489601229184018347893619173877794553438771544814565494308305896888051970897678053336429100966773067188131229371975733634816811863716552225150774280192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1079442627033722306721729365164651439376333593141949971516668657696399505018368405332765387528699424319225603065394565253767650753701 : Int) * (148489601229184018347893619173877794553438771544814565494308305896888051970897678053336429100966773067188131229371975733634816811863716552225150774280192 : Int) = (1079442627033722306721729365164651439376333593141949971516668657696399505018368405332765387528699424319225603065394565253767650753701 : Int) * 1 * 296979202458368036695787238347755589106877543089629130988616611793776103941795356106672858201933546134376262458743951467269633623727433104450301548560384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2)))) = N3.frac (1079442627033722306721729365164651439376333593141949971516668657696399505018368405332765387528699424319225603065394565253767650753701) (148489601229184018347893619173877794553438771544814565494308305896888051970897678053336429100966773067188131229371975733634816811863716552225150774280192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G024082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G024082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G024082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G024082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1042171328173 : Int) * 274877906944 - (260542832043 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G024082F01LogUp - q11EdgeS002G024082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1042171328172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (260542832043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1042171328172 : Int) = (1 : Int) * 1099511627776 * (260542832043 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G024082F01LogUp - q11EdgeS002G024082F01LogDown) / q11EdgeS002G024082F01LogDown) = N3.frac (1) (1042171328172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (148489601229184018347893619173877794553438771544814565494308305896888051970897678053336429100966773067188131229371975733634816811863716552225150774280192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27484690758954975418092257889321040649543530293684324297591857027376215544221789411691745001887317709389858801338405396424086240072 : Int) * 148489601229184018347893619173877794553438771544814565494308305896888051970897678053336429100966773067188131229371975733634816811863716552225150774280192 - (1079442627033722306721729365164651439376333593141949971516668657696399505018368405332765387528699424319225603065394565253767650753701 : Int) * 513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685) * (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 : Int) = (-1312255980198855889158847388958878413942147768889037742932281187361169119597159515790216492309917368064598634703176305069686145377653323781108658856597081 : Int) * 513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685 * 148489601229184018347893619173877794553438771544814565494308305896888051970897678053336429100966773067188131229371975733634816811863716552225150774280192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2))))) = N3.frac (-1312255980198855889158847388958878413942147768889037742932281187361169119597159515790216492309917368064598634703176305069686145377653323781108658856597081) (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G024082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1312255980198855889158847388958878413942147768889037742932281187361169119597159515790216492309917368064598634703176305069686145377653323781108658856597081 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680) * (2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000 : Int) = (6353220175414811005491314415844319843925518267736466754610630461829910546543122734075715419551100494689281931069470467907701225021045803906929776191593691651931485655799 : Int) * 24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2))))) + ((q11EdgeS002G024082F01LogK : Rat) * L2.lo)) = N3.frac (6353220175414811005491314415844319843925518267736466754610630461829910546543122734075715419551100494689281931069470467907701225021045803906929776191593691651931485655799) (2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (148489601229184018347893619173877794553438771544814565494308305896888051970897678053336429100966773067188131229371975733634816811863716552225150774280192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27484690758954975418092257889321040649543530293684324297591857027376215544221789411691745001887317709389858801338405396424086240072 : Int) * 148489601229184018347893619173877794553438771544814565494308305896888051970897678053336429100966773067188131229371975733634816811863716552225150774280192 + (1079442627033722306721729365164651439376333593141949971516668657696399505018368405332765387528699424319225603065394565253767650753701 : Int) * 513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685) * (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 : Int) = (-1312255980198855888802631322037750052723977078384702767938091101624325628996658858750404655653855794304786056818705495044341696366073117247365334107875751 : Int) * 513159389118748527939886274706264106177053722263746571363264724122048688063456938285444203045744360623624841221366558811506837846685 * 148489601229184018347893619173877794553438771544814565494308305896888051970897678053336429100966773067188131229371975733634816811863716552225150774280192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2))))) = N3.frac (-1312255980198855888802631322037750052723977078384702767938091101624325628996658858750404655653855794304786056818705495044341696366073117247365334107875751) (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1042171328172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1312255980198855888802631322037750052723977078384702767938091101624325628996658858750404655653855794304786056818705495044341696366073117247365334107875751 : Int) * 1042171328172 + (1 : Int) * 24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680) * (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 : Int) = (-1312255980175346525667694114699617212149868530732765516495340609779660539653782470187713955679026213879033996862919907225472767656489303945691871313062311 : Int) * 24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 * 1042171328172 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2))))) + ((q11EdgeS002G024082F01LogUp - q11EdgeS002G024082F01LogDown) / q11EdgeS002G024082F01LogDown)) = N3.frac (-1312255980175346525667694114699617212149868530732765516495340609779660539653782470187713955679026213879033996862919907225472767656489303945691871313062311) (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G024082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1312255980175346525667694114699617212149868530732765516495340609779660539653782470187713955679026213879033996862919907225472767656489303945691871313062311 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680) * (2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000 : Int) = (6353220175417053033116317888274598875097497125426422615782563651870602512902225033527014004578002085198769720323362838901177858506129338511919377960026768789351052717321 : Int) * 24500784202815363027402447163689836101317397304894403306560870472986528575198116878800510801659517556086041652846375996049744773957513231117149877756231680 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2))))) + ((q11EdgeS002G024082F01LogUp - q11EdgeS002G024082F01LogDown) / q11EdgeS002G024082F01LogDown)) + ((q11EdgeS002G024082F01LogK : Rat) * L2.hi)) = N3.frac (6353220175417053033116317888274598875097497125426422615782563651870602512902225033527014004578002085198769720323362838901177858506129338511919377960026768789351052717321) (2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2989603966593 : Int) * 2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000 ≤ (6353220175414811005491314415844319843925518267736466754610630461829910546543122734075715419551100494689281931069470467907701225021045803906929776191593691651931485655799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217351119330196527304243841487510416098654318135153462227272390709509638561233230554816544449235904654181632172967327246401966641056944573767030004210207833553343873024 rfl
  have hInt115 : (6353220175414811005491314415844319843925518267736466754610630461829910546543122734075715419551100494689281931069470467907701225021045803906929776191593691651931485655799 : Int) * 1099511627776 < ((2989603966593 : Int)+1) * 2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2119225743273502491880102087056518447933842830845407155845320389688528136020496360700420157674360053682271009585605823011637963126314541242916727563789792166446656126975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2))))) + ((q11EdgeS002G024082F01LogK : Rat) * L2.lo))) = N3.frac (2989603966593) 1099511627776 := root129_rdn_cert (2989603966593 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2989603966595 : Int)-1) * 2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000 < (6353220175417053033116317888274598875097497125426422615782563651870602512902225033527014004578002085198769720323362838901177858506129338511919377960026768789351052717321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345909700212824797588334146726200369806581211898729630516255219214273287781402499233688373175952280860570365359973737593106985741427670720944128720968827920800699908095 rfl
  have hInt119 : (6353220175417053033116317888274598875097497125426422615782563651870602512902225033527014004578002085198769720323362838901177858506129338511919377960026768789351052717321 : Int) * 1099511627776 ≤ (2989603966595 : Int) * 2336576862603699019184345928544028864032497148980560618072592780398037774581729591255236702123595958336452641758573150258039929767371485816683757568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1990667162390874221596011781817828494225915937081830987556337561183764486800327092021548328947643677475882276398599412664932944025943815095739628847031172079199300091904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2))))) + ((q11EdgeS002G024082F01LogUp - q11EdgeS002G024082F01LogDown) / q11EdgeS002G024082F01LogDown)) + ((q11EdgeS002G024082F01LogK : Rat) * L2.hi))) = N3.frac (2989603966595) 1099511627776 := root129_rup_cert (2989603966595 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G024082F01LogPositive.lo = N3.frac (2989603966593) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G024082F01LogPositive.hi = N3.frac (2989603966595) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2989603966593 : Int) * 1099511627776 = (2989603966593 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2))))) + ((q11EdgeS002G024082F01LogK : Rat) * L2.lo))) = q11EdgeS002G024082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2989603966595 : Int) * 1099511627776 = (2989603966595 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G024082F01LogY * q11EdgeS002G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F01LogY) * q11EdgeS002G024082F01LogP6) / ((1 : Rat) - (q11EdgeS002G024082F01LogY ^ 2))))) + ((q11EdgeS002G024082F01LogUp - q11EdgeS002G024082F01LogDown) / q11EdgeS002G024082F01LogDown)) + ((q11EdgeS002G024082F01LogK : Rat) * L2.hi))) = q11EdgeS002G024082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G024082F01LogValue : QI := ⟨((2989603966593 : Rat) / 1099511627776), ((2989603966595 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082F01LogValue_exact : logI q11EdgeS002G024082F01LogArgument = q11EdgeS002G024082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082F01LogArgument q11EdgeS002G024082F01LogK q11EdgeS002G024082F01LogPositive q11EdgeS002G024082F01LogValue q11EdgeS002G024082F01LogK_exact q11EdgeS002G024082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F01LogArgument = N3.frac (38404770511016283314997713893212733523401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (38404770511016283314997713893212733523401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38404770511016283314997713893212733523400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082F01LogPositive.lo = N3.frac (2989603966593) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G024082F01LogPositive.hi = N3.frac (2989603966595) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G024082F01LogValue.lo = N3.frac (2989603966593) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G024082F01LogValue.hi = N3.frac (2989603966595) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2989603966593 : Int) * 1099511627776 = (2989603966593 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G024082F01LogPositive.lo = q11EdgeS002G024082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2989603966595 : Int) * 1099511627776 = (2989603966595 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G024082F01LogPositive.hi = q11EdgeS002G024082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082F01AtanMagnitude : Rat := ((195755426262317316701 : Rat) / 9196934265000000000)
def q11EdgeS002G024082F01AtanReduced : Rat := ((9196934265000000000 : Rat) / 195755426262317316701)
def q11EdgeS002G024082F01AtanRatio : Rat := ((9196934265000000000 : Rat) / 195755426262317316701)
def q11EdgeS002G024082F01AtanDown : Rat := ((6457123793 : Rat) / 137438953472)
def q11EdgeS002G024082F01AtanUp : Rat := ((51656990345 : Rat) / 1099511627776)
def q11EdgeS002G024082F01AtanIndex : Nat := 0
theorem q11EdgeS002G024082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082F01AtanArgument = q11EdgeS002G024082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082F01AtanArgument = N3.frac (195755426262317316701) (9196934265000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (0 : Int) * 9196934265000000000 ≤ (195755426262317316701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195755426262317316701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082F01AtanMagnitude = N3.frac (195755426262317316701) (9196934265000000000) := rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195755426262317316701 : Int) * 9196934265000000000 = (195755426262317316701 : Int) * 9196934265000000000 := rfl
  have hBridge11 : q11EdgeS002G024082F01AtanArgument = q11EdgeS002G024082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082F01AtanMagnitude = q11EdgeS002G024082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G024082F01AtanMagnitude = N3.frac (195755426262317316701) (9196934265000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (1 : Int) * 9196934265000000000 < (195755426262317316701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186558491997317316700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9196934265000000000 * (195755426262317316701 : Int) = (9196934265000000000 : Int) * 1 * (195755426262317316701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082F01AtanMagnitude) = N3.frac (9196934265000000000) (195755426262317316701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082F01AtanReduced = N3.frac (9196934265000000000) (195755426262317316701) := rfl
  have hInt14 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9196934265000000000 : Int) * 195755426262317316701 = (9196934265000000000 : Int) * 195755426262317316701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082F01AtanMagnitude) = q11EdgeS002G024082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082F01AtanIndex_exact : atIdx q11EdgeS002G024082F01AtanReduced = q11EdgeS002G024082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G024082F01AtanReduced = N3.frac (9196934265000000000) (195755426262317316701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (195755426262317316701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195755426262317316700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9196934265000000000 : Int) * 8 < (1 : Int) * 195755426262317316701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122179952142317316700 rfl
  have hBridge13 : q11EdgeS002G024082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082F01AtanIndex]
theorem q11EdgeS002G024082F01AtanRatio_exact : (q11EdgeS002G024082F01AtanReduced - (q11EdgeS002G024082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082F01AtanReduced * ((q11EdgeS002G024082F01AtanIndex : Rat) / 4)) = q11EdgeS002G024082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G024082F01AtanReduced = N3.frac (9196934265000000000) (195755426262317316701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9196934265000000000 : Int) * 1 - (0 : Int) * 195755426262317316701) * (195755426262317316701 : Int) = (9196934265000000000 : Int) * 195755426262317316701 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082F01AtanReduced - ((q11EdgeS002G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (9196934265000000000) (195755426262317316701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9196934265000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 195755426262317316701 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082F01AtanReduced * ((q11EdgeS002G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082F01AtanReduced * ((q11EdgeS002G024082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9196934265000000000 : Int) * 1 * (195755426262317316701 : Int) = (9196934265000000000 : Int) * 195755426262317316701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082F01AtanReduced - ((q11EdgeS002G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082F01AtanReduced * ((q11EdgeS002G024082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9196934265000000000) (195755426262317316701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082F01AtanRatio = N3.frac (9196934265000000000) (195755426262317316701) := rfl
  have hInt35 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (195755426262317316701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9196934265000000000 : Int) * 195755426262317316701 = (9196934265000000000 : Int) * 195755426262317316701 := rfl
  have hBridge38 : ((q11EdgeS002G024082F01AtanReduced - ((q11EdgeS002G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082F01AtanReduced * ((q11EdgeS002G024082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082F01AtanDown_exact : rdn q11EdgeS002G024082F01AtanRatio = q11EdgeS002G024082F01AtanDown := by
  have hBridge1 : q11EdgeS002G024082F01AtanRatio = N3.frac (9196934265000000000) (195755426262317316701) := rfl
  have hInt2 : 0 < (195755426262317316701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51656990344 : Int) * 195755426262317316701 ≤ (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40890504752453064856 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 < ((51656990344 : Int)+1) * 195755426262317316701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154864921509864251844 rfl
  have hBridge5 : (rdn q11EdgeS002G024082F01AtanRatio) = N3.frac (51656990344) 1099511627776 := root129_rdn_cert (51656990344 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51656990344 : Int) * 137438953472 = (6457123793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082F01AtanRatio) = q11EdgeS002G024082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082F01AtanUp_exact : rup q11EdgeS002G024082F01AtanRatio = q11EdgeS002G024082F01AtanUp := by
  have hBridge1 : q11EdgeS002G024082F01AtanRatio = N3.frac (9196934265000000000) (195755426262317316701) := rfl
  have hInt2 : 0 < (195755426262317316701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51656990345 : Int)-1) * 195755426262317316701 < (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40890504752453064855 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 ≤ (51656990345 : Int) * 195755426262317316701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154864921509864251845 rfl
  have hBridge5 : (rup q11EdgeS002G024082F01AtanRatio) = N3.frac (51656990345) 1099511627776 := root129_rup_cert (51656990345 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082F01AtanUp = N3.frac (51656990345) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51656990345 : Int) * 1099511627776 = (51656990345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082F01AtanRatio) = q11EdgeS002G024082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082F01AtanH0 : Rat := ((8326881850148493204022708545844995726380379953827149600968799172690484041655305319056696511268917789644499942145637 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G024082F01AtanH1 : Rat := ((146854094184897537284365004047702228115676211030004639741003020965399109668421137449279626427 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G024082F01AtanH2 : Rat := ((4663459227214617329324171054707367844960007784142796546197325944437797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G024082F01AtanH3 : Rat := ((35263845805002459771216545185428556096878430975 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G024082F01AtanH4 : Rat := ((207408875217161249040983 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G024082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082F01AtanP1 : Rat := ((41694447678126706849 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G024082F01AtanP2 : Rat := ((1738426967184045535856165547869583508801 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G024082F01AtanP3 : Rat := ((72482752225499680194352884182275405229147860603420538478049 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G024082F01AtanP4 : Rat := ((3022128320232718534410520002534209859861751132701738597775750437072658844457601 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G024082F01AtanP5 : Rat := ((126005971124528036073410619530634095469050076661937688806240931930257449421073234570133681736809249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G024082F01AtanP6 : Rat := ((5253749370183178842063289577092608403981029794951898372265101379011060129976375778565580678391516907418613769254846401 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G024082F01AtanH6_exact : hsum (-q11EdgeS002G024082F01AtanDown ^ 2) 6 0 = q11EdgeS002G024082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge8 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (-41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082F01AtanH5_exact : hsum (-q11EdgeS002G024082F01AtanDown ^ 2) 5 1 = q11EdgeS002G024082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge8 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (-41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-41694447678126706849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH6)) = q11EdgeS002G024082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F01AtanDown ^ 2) 5 0 q11EdgeS002G024082F01AtanH6 q11EdgeS002G024082F01AtanH5 q11EdgeS002G024082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2702a34d8b65ece0 : q11EdgeS002G024082F01AtanH4 = N3.frac (207408875217161249040983) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanH4_exact : hsum (-q11EdgeS002G024082F01AtanDown ^ 2) 4 2 = q11EdgeS002G024082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge8 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (-41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F01AtanH4 = N3.frac (207408875217161249040983) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2702a34d8b65ece0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-41694447678126706849 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-41694447678126706849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH5) = N3.frac (-41694447678126706849) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-41694447678126706849 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207408875217161249040983 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH5)) = N3.frac (207408875217161249040983) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207408875217161249040983 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207408875217161249040983 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH5)) = q11EdgeS002G024082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F01AtanDown ^ 2) 4 1 q11EdgeS002G024082F01AtanH5 q11EdgeS002G024082F01AtanH4 q11EdgeS002G024082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f9acaf889b880444 : q11EdgeS002G024082F01AtanH3 = N3.frac (35263845805002459771216545185428556096878430975) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanH3_exact : hsum (-q11EdgeS002G024082F01AtanDown ^ 2) 3 3 = q11EdgeS002G024082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge8 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (-41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F01AtanH3 = N3.frac (35263845805002459771216545185428556096878430975) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f9acaf889b880444
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F01AtanH4 = N3.frac (207408875217161249040983) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2702a34d8b65ece0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-41694447678126706849 : Int) * (207408875217161249040983 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-8647798495721040710861794063778361227792567 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH4) = N3.frac (-8647798495721040710861794063778361227792567) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-8647798495721040710861794063778361227792567 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35263845805002459771216545185428556096878430975 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH4)) = N3.frac (35263845805002459771216545185428556096878430975) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35263845805002459771216545185428556096878430975 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35263845805002459771216545185428556096878430975 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH4)) = q11EdgeS002G024082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F01AtanDown ^ 2) 3 2 q11EdgeS002G024082F01AtanH4 q11EdgeS002G024082F01AtanH3 q11EdgeS002G024082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aff65965ee890fd8 : q11EdgeS002G024082F01AtanH2 = N3.frac (4663459227214617329324171054707367844960007784142796546197325944437797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanH2_exact : hsum (-q11EdgeS002G024082F01AtanDown ^ 2) 2 4 = q11EdgeS002G024082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge8 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (-41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F01AtanH2 = N3.frac (4663459227214617329324171054707367844960007784142796546197325944437797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aff65965ee890fd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F01AtanH3 = N3.frac (35263845805002459771216545185428556096878430975) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f9acaf889b880444
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-41694447678126706849 : Int) * (35263845805002459771216545185428556096878430975 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1470306573846203020377861823756633849525497412471527230774906247775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH3) = N3.frac (-1470306573846203020377861823756633849525497412471527230774906247775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1470306573846203020377861823756633849525497412471527230774906247775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4663459227214617329324171054707367844960007784142796546197325944437797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH3)) = N3.frac (4663459227214617329324171054707367844960007784142796546197325944437797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4663459227214617329324171054707367844960007784142796546197325944437797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4663459227214617329324171054707367844960007784142796546197325944437797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH3)) = q11EdgeS002G024082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F01AtanDown ^ 2) 2 3 q11EdgeS002G024082F01AtanH3 q11EdgeS002G024082F01AtanH2 q11EdgeS002G024082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_41b73a98b3c496c2 : q11EdgeS002G024082F01AtanH1 = N3.frac (146854094184897537284365004047702228115676211030004639741003020965399109668421137449279626427) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanH1_exact : hsum (-q11EdgeS002G024082F01AtanDown ^ 2) 1 5 = q11EdgeS002G024082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge8 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (-41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F01AtanH1 = N3.frac (146854094184897537284365004047702228115676211030004639741003020965399109668421137449279626427) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_41b73a98b3c496c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F01AtanH2 = N3.frac (4663459227214617329324171054707367844960007784142796546197325944437797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aff65965ee890fd8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-41694447678126706849 : Int) * (4663459227214617329324171054707367844960007784142796546197325944437797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-194440356748177068138419084349757885226663637755133351793367722370290408244731028334371653 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH2) = N3.frac (-194440356748177068138419084349757885226663637755133351793367722370290408244731028334371653) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-194440356748177068138419084349757885226663637755133351793367722370290408244731028334371653 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146854094184897537284365004047702228115676211030004639741003020965399109668421137449279626427 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH2)) = N3.frac (146854094184897537284365004047702228115676211030004639741003020965399109668421137449279626427) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146854094184897537284365004047702228115676211030004639741003020965399109668421137449279626427 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146854094184897537284365004047702228115676211030004639741003020965399109668421137449279626427 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH2)) = q11EdgeS002G024082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F01AtanDown ^ 2) 1 4 q11EdgeS002G024082F01AtanH2 q11EdgeS002G024082F01AtanH1 q11EdgeS002G024082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_18cd60f86d17b5a2 : q11EdgeS002G024082F01AtanH0 = N3.frac (8326881850148493204022708545844995726380379953827149600968799172690484041655305319056696511268917789644499942145637) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanH0_exact : hsum (-q11EdgeS002G024082F01AtanDown ^ 2) 0 6 = q11EdgeS002G024082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge8 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (-41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F01AtanH0 = N3.frac (8326881850148493204022708545844995726380379953827149600968799172690484041655305319056696511268917789644499942145637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_18cd60f86d17b5a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F01AtanH1 = N3.frac (146854094184897537284365004047702228115676211030004639741003020965399109668421137449279626427) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_41b73a98b3c496c2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-41694447678126706849 : Int) * (146854094184897537284365004047702228115676211030004639741003020965399109668421137449279626427 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-6123000346310901845630928459058340672921838907394631479982360861238732895343775703461726839983131705290462298523 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH1) = N3.frac (-6123000346310901845630928459058340672921838907394631479982360861238732895343775703461726839983131705290462298523) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-6123000346310901845630928459058340672921838907394631479982360861238732895343775703461726839983131705290462298523 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8326881850148493204022708545844995726380379953827149600968799172690484041655305319056696511268917789644499942145637 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH1)) = N3.frac (8326881850148493204022708545844995726380379953827149600968799172690484041655305319056696511268917789644499942145637) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8326881850148493204022708545844995726380379953827149600968799172690484041655305319056696511268917789644499942145637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8326881850148493204022708545844995726380379953827149600968799172690484041655305319056696511268917789644499942145637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082F01AtanDown ^ 2)) * q11EdgeS002G024082F01AtanH1)) = q11EdgeS002G024082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F01AtanDown ^ 2) 0 5 q11EdgeS002G024082F01AtanH1 q11EdgeS002G024082F01AtanH0 q11EdgeS002G024082F01AtanH1_exact hBridge33
theorem q11EdgeS002G024082F01AtanP0_exact : (q11EdgeS002G024082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G024082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a413824974153a78 : q11EdgeS002G024082F01AtanP1 = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanP1_exact : (q11EdgeS002G024082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G024082F01AtanP1 = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a413824974153a78
  have hBridge2 : q11EdgeS002G024082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge10 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (41694447678126706849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F01AtanP0 * (q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41694447678126706849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (41694447678126706849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F01AtanP0 * (q11EdgeS002G024082F01AtanDown ^ 2)) = q11EdgeS002G024082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01AtanDown ^ 2) 0 q11EdgeS002G024082F01AtanP0 q11EdgeS002G024082F01AtanP1 q11EdgeS002G024082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f4ca2bf9737f1a0d : q11EdgeS002G024082F01AtanP2 = N3.frac (1738426967184045535856165547869583508801) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanP2_exact : (q11EdgeS002G024082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G024082F01AtanP2 = N3.frac (1738426967184045535856165547869583508801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f4ca2bf9737f1a0d
  have hBridge2 : q11EdgeS002G024082F01AtanP1 = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a413824974153a78
  have hBridge3 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge10 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41694447678126706849 : Int) * (41694447678126706849 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1738426967184045535856165547869583508801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F01AtanP1 * (q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (1738426967184045535856165547869583508801) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1738426967184045535856165547869583508801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1738426967184045535856165547869583508801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F01AtanP1 * (q11EdgeS002G024082F01AtanDown ^ 2)) = q11EdgeS002G024082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01AtanDown ^ 2) 1 q11EdgeS002G024082F01AtanP1 q11EdgeS002G024082F01AtanP2 q11EdgeS002G024082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e93484d19d3859ce : q11EdgeS002G024082F01AtanP3 = N3.frac (72482752225499680194352884182275405229147860603420538478049) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanP3_exact : (q11EdgeS002G024082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G024082F01AtanP3 = N3.frac (72482752225499680194352884182275405229147860603420538478049) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e93484d19d3859ce
  have hBridge2 : q11EdgeS002G024082F01AtanP2 = N3.frac (1738426967184045535856165547869583508801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f4ca2bf9737f1a0d
  have hBridge3 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge10 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1738426967184045535856165547869583508801 : Int) * (41694447678126706849 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (72482752225499680194352884182275405229147860603420538478049 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F01AtanP2 * (q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (72482752225499680194352884182275405229147860603420538478049) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72482752225499680194352884182275405229147860603420538478049 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (72482752225499680194352884182275405229147860603420538478049 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F01AtanP2 * (q11EdgeS002G024082F01AtanDown ^ 2)) = q11EdgeS002G024082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01AtanDown ^ 2) 2 q11EdgeS002G024082F01AtanP2 q11EdgeS002G024082F01AtanP3 q11EdgeS002G024082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_25e9c1334e9047bb : q11EdgeS002G024082F01AtanP4 = N3.frac (3022128320232718534410520002534209859861751132701738597775750437072658844457601) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanP4_exact : (q11EdgeS002G024082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G024082F01AtanP4 = N3.frac (3022128320232718534410520002534209859861751132701738597775750437072658844457601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_25e9c1334e9047bb
  have hBridge2 : q11EdgeS002G024082F01AtanP3 = N3.frac (72482752225499680194352884182275405229147860603420538478049) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e93484d19d3859ce
  have hBridge3 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge10 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72482752225499680194352884182275405229147860603420538478049 : Int) * (41694447678126706849 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (3022128320232718534410520002534209859861751132701738597775750437072658844457601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F01AtanP3 * (q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (3022128320232718534410520002534209859861751132701738597775750437072658844457601) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3022128320232718534410520002534209859861751132701738597775750437072658844457601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (3022128320232718534410520002534209859861751132701738597775750437072658844457601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F01AtanP3 * (q11EdgeS002G024082F01AtanDown ^ 2)) = q11EdgeS002G024082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01AtanDown ^ 2) 3 q11EdgeS002G024082F01AtanP3 q11EdgeS002G024082F01AtanP4 q11EdgeS002G024082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_815dd17aacb990c3 : q11EdgeS002G024082F01AtanP5 = N3.frac (126005971124528036073410619530634095469050076661937688806240931930257449421073234570133681736809249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanP5_exact : (q11EdgeS002G024082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G024082F01AtanP5 = N3.frac (126005971124528036073410619530634095469050076661937688806240931930257449421073234570133681736809249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_815dd17aacb990c3
  have hBridge2 : q11EdgeS002G024082F01AtanP4 = N3.frac (3022128320232718534410520002534209859861751132701738597775750437072658844457601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_25e9c1334e9047bb
  have hBridge3 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge10 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3022128320232718534410520002534209859861751132701738597775750437072658844457601 : Int) * (41694447678126706849 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (126005971124528036073410619530634095469050076661937688806240931930257449421073234570133681736809249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F01AtanP4 * (q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (126005971124528036073410619530634095469050076661937688806240931930257449421073234570133681736809249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126005971124528036073410619530634095469050076661937688806240931930257449421073234570133681736809249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (126005971124528036073410619530634095469050076661937688806240931930257449421073234570133681736809249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F01AtanP4 * (q11EdgeS002G024082F01AtanDown ^ 2)) = q11EdgeS002G024082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01AtanDown ^ 2) 4 q11EdgeS002G024082F01AtanP4 q11EdgeS002G024082F01AtanP5 q11EdgeS002G024082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d315f4a490acfe38 : q11EdgeS002G024082F01AtanP6 = N3.frac (5253749370183178842063289577092608403981029794951898372265101379011060129976375778565580678391516907418613769254846401) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanP6_exact : (q11EdgeS002G024082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G024082F01AtanP6 = N3.frac (5253749370183178842063289577092608403981029794951898372265101379011060129976375778565580678391516907418613769254846401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d315f4a490acfe38
  have hBridge2 : q11EdgeS002G024082F01AtanP5 = N3.frac (126005971124528036073410619530634095469050076661937688806240931930257449421073234570133681736809249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_815dd17aacb990c3
  have hBridge3 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6457123793 : Int) * (6457123793 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (41694447678126706849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F01AtanDown ^ 2) = (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanDown) := pow_two q11EdgeS002G024082F01AtanDown
  have hBridge10 : (q11EdgeS002G024082F01AtanDown ^ 2) = N3.frac (41694447678126706849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126005971124528036073410619530634095469050076661937688806240931930257449421073234570133681736809249 : Int) * (41694447678126706849 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (5253749370183178842063289577092608403981029794951898372265101379011060129976375778565580678391516907418613769254846401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F01AtanP5 * (q11EdgeS002G024082F01AtanDown ^ 2)) = N3.frac (5253749370183178842063289577092608403981029794951898372265101379011060129976375778565580678391516907418613769254846401) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5253749370183178842063289577092608403981029794951898372265101379011060129976375778565580678391516907418613769254846401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (5253749370183178842063289577092608403981029794951898372265101379011060129976375778565580678391516907418613769254846401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F01AtanP5 * (q11EdgeS002G024082F01AtanDown ^ 2)) = q11EdgeS002G024082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F01AtanDown ^ 2) 5 q11EdgeS002G024082F01AtanP5 q11EdgeS002G024082F01AtanP6 q11EdgeS002G024082F01AtanP5_exact hBridge19
def q11EdgeS002G024082F01AtanSeries : QI := ⟨((13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327 : Rat) / (45045 * 2 ^ 481)), ((13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G024082F01AtanShifted : QI := ⟨((13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327 : Rat) / (45045 * 2 ^ 481)), ((13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G024082F01AtanPositive : QI := ⟨((8174224250048555575726575442931192306541009736947093541079745845105734361146728569598633588736255179018784714409208908108629112369280072229659793838123886432544139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8174224250053434287517603634052851134586908138774175558396395574889624289126080282821489592484526316312525160149247406001178585528105718149026746008967686178413173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G024082F01AtanValue : QI := ⟨((837744896411 : Rat) / 549755813888), ((209436224103 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_4236a2792a55d266 : q11EdgeS002G024082F01AtanSeries.lo = N3.frac (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fc976dfaf01c93f : q11EdgeS002G024082F01AtanSeries.hi = N3.frac (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanSeries_exact : atser q11EdgeS002G024082F01AtanRatio = q11EdgeS002G024082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082F01AtanRatio q11EdgeS002G024082F01AtanDown q11EdgeS002G024082F01AtanUp q11EdgeS002G024082F01AtanH0 q11EdgeS002G024082F01AtanP6 q11EdgeS002G024082F01AtanSeries
    q11EdgeS002G024082F01AtanDown_exact q11EdgeS002G024082F01AtanUp_exact q11EdgeS002G024082F01AtanH0_exact q11EdgeS002G024082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F01AtanDown = N3.frac (6457123793) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G024082F01AtanUp = N3.frac (51656990345) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082F01AtanH0 = N3.frac (8326881850148493204022708545844995726380379953827149600968799172690484041655305319056696511268917789644499942145637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_18cd60f86d17b5a2
  have hBridge7 : q11EdgeS002G024082F01AtanP6 = N3.frac (5253749370183178842063289577092608403981029794951898372265101379011060129976375778565580678391516907418613769254846401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d315f4a490acfe38
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6457123793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6457123793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6457123793 : Int) * (8326881850148493204022708545844995726380379953827149600968799172690484041655305319056696511268917789644499942145637 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (53767706916093696050793834663680153194794069168237529097786088988618440330059275080360451358894621680874469588015716143841141 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanH0) = N3.frac (53767706916093696050793834663680153194794069168237529097786088988618440330059275080360451358894621680874469588015716143841141) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6457123793 : Int) * (5253749370183178842063289577092608403981029794951898372265101379011060129976375778565580678391516907418613769254846401 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (33924110060668568869461056340093589489777663409625814270070957417969427175424128567684710409302944792254509180532880576457518993 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanP6) = N3.frac (33924110060668568869461056340093589489777663409625814270070957417969427175424128567684710409302944792254509180532880576457518993) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (33924110060668568869461056340093589489777663409625814270070957417969427175424128567684710409302944792254509180532880576457518993 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (33924110060668568869461056340093589489777663409625814270070957417969427175424128567684710409302944792254509180532880576457518993 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanP6) / (13 : Rat)) = N3.frac (33924110060668568869461056340093589489777663409625814270070957417969427175424128567684710409302944792254509180532880576457518993) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((53767706916093696050793834663680153194794069168237529097786088988618440330059275080360451358894621680874469588015716143841141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (33924110060668568869461056340093589489777663409625814270070957417969427175424128567684710409302944792254509180532880576457518993 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanH0) - ((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanP6) / (13 : Rat))) = N3.frac (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((53767706916093696050793834663680153194794069168237529097786088988618440330059275080360451358894621680874469588015716143841141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (33924110060668568869461056340093589489777663409625814270070957417969427175424128567684710409302944792254509180532880576457518993 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13203362484068602967330289595303117771959879927286759636844926731063361029917056329062404264157201254135862737921815525813832638499195940664819601817 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanH0) + ((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanP6) / (13 : Rat))) = N3.frac (13203362484068602967330289595303117771959879927286759636844926731063361029917056329062404264157201254135862737921815525813832638499195940664819601817) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51656990345 : Int) * 137438953472 - (6457123793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G024082F01AtanUp - q11EdgeS002G024082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13203362484068602967330289595303117771959879927286759636844926731063361029917056329062404264157201254135862737921815525813832638499195940664819601817 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanH0) + ((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G024082F01AtanUp - q11EdgeS002G024082F01AtanDown)) = N3.frac (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082F01AtanSeries.lo = N3.frac (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4236a2792a55d266
  have hBridge52 : q11EdgeS002G024082F01AtanSeries.hi = N3.frac (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3fc976dfaf01c93f
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanH0) - ((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanP6) / (13 : Rat))) = q11EdgeS002G024082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanH0) + ((q11EdgeS002G024082F01AtanDown * q11EdgeS002G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G024082F01AtanUp - q11EdgeS002G024082F01AtanDown)) = q11EdgeS002G024082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a0d040484a89d950 : q11EdgeS002G024082F01AtanShifted.lo = N3.frac (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95007108c56e6b70 : q11EdgeS002G024082F01AtanShifted.hi = N3.frac (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanShifted_exact : atanS q11EdgeS002G024082F01AtanReduced = q11EdgeS002G024082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082F01AtanReduced q11EdgeS002G024082F01AtanRatio q11EdgeS002G024082F01AtanIndex q11EdgeS002G024082F01AtanSeries q11EdgeS002G024082F01AtanShifted
    q11EdgeS002G024082F01AtanIndex_exact q11EdgeS002G024082F01AtanRatio_exact q11EdgeS002G024082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F01AtanSeries.lo = N3.frac (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4236a2792a55d266
  have hBridge5 : q11EdgeS002G024082F01AtanSeries.hi = N3.frac (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3fc976dfaf01c93f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082F01AtanSeries.lo) = N3.frac (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082F01AtanSeries.hi) = N3.frac (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082F01AtanShifted.lo = N3.frac (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a0d040484a89d950
  have hBridge17 : q11EdgeS002G024082F01AtanShifted.hi = N3.frac (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_95007108c56e6b70
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082F01AtanSeries.lo) = q11EdgeS002G024082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082F01AtanSeries.hi) = q11EdgeS002G024082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_03ea20933dddaad7 : q11EdgeS002G024082F01AtanPositive.lo = N3.frac (8174224250048555575726575442931192306541009736947093541079745845105734361146728569598633588736255179018784714409208908108629112369280072229659793838123886432544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6427c44fe231d232 : q11EdgeS002G024082F01AtanPositive.hi = N3.frac (8174224250053434287517603634052851134586908138774175558396395574889624289126080282821489592484526316312525160149247406001178585528105718149026746008967686178413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F01AtanPositive_exact : atanP q11EdgeS002G024082F01AtanMagnitude = q11EdgeS002G024082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082F01AtanMagnitude q11EdgeS002G024082F01AtanReduced q11EdgeS002G024082F01AtanShifted q11EdgeS002G024082F01AtanPositive
    q11EdgeS002G024082F01AtanReduced_exact q11EdgeS002G024082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F01AtanMagnitude = N3.frac (195755426262317316701) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (1 : Int) * 9196934265000000000 < (195755426262317316701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186558491997317316700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082F01AtanShifted.lo = N3.frac (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a0d040484a89d950
  have hBridge24 : q11EdgeS002G024082F01AtanShifted.hi = N3.frac (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_95007108c56e6b70
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (13203362484324387735579474067059323169821717147989570379752428621886640139464649272289498088033984659443686798942788555390037794632133957308264501657 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8174224250048555575726575442931192306541009736947093541079745845105734361146728569598633588736255179018784714409208908108629112369280072229659793838123886432544139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082F01AtanShifted.hi) = N3.frac (8174224250048555575726575442931192306541009736947093541079745845105734361146728569598633588736255179018784714409208908108629112369280072229659793838123886432544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (13203362484068602732236206874869935506594759490438184472685719302356468138325321422534273938467990280080819601452408115490084017406333545814212980327 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8174224250053434287517603634052851134586908138774175558396395574889624289126080282821489592484526316312525160149247406001178585528105718149026746008967686178413173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082F01AtanShifted.lo) = N3.frac (8174224250053434287517603634052851134586908138774175558396395574889624289126080282821489592484526316312525160149247406001178585528105718149026746008967686178413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082F01AtanPositive.lo = N3.frac (8174224250048555575726575442931192306541009736947093541079745845105734361146728569598633588736255179018784714409208908108629112369280072229659793838123886432544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_03ea20933dddaad7
  have hBridge46 : q11EdgeS002G024082F01AtanPositive.hi = N3.frac (8174224250053434287517603634052851134586908138774175558396395574889624289126080282821489592484526316312525160149247406001178585528105718149026746008967686178413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6427c44fe231d232
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8174224250048555575726575442931192306541009736947093541079745845105734361146728569598633588736255179018784714409208908108629112369280072229659793838123886432544139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8174224250048555575726575442931192306541009736947093541079745845105734361146728569598633588736255179018784714409208908108629112369280072229659793838123886432544139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082F01AtanShifted.hi) = q11EdgeS002G024082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8174224250053434287517603634052851134586908138774175558396395574889624289126080282821489592484526316312525160149247406001178585528105718149026746008967686178413173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8174224250053434287517603634052851134586908138774175558396395574889624289126080282821489592484526316312525160149247406001178585528105718149026746008967686178413173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082F01AtanShifted.lo) = q11EdgeS002G024082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082F01AtanValue_exact : atanI q11EdgeS002G024082F01AtanArgument = q11EdgeS002G024082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082F01AtanArgument q11EdgeS002G024082F01AtanMagnitude q11EdgeS002G024082F01AtanPositive q11EdgeS002G024082F01AtanValue
    q11EdgeS002G024082F01AtanMagnitude_exact q11EdgeS002G024082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F01AtanArgument = N3.frac (195755426262317316701) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (0 : Int) * 9196934265000000000 ≤ (195755426262317316701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195755426262317316701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082F01AtanPositive.lo = N3.frac (8174224250048555575726575442931192306541009736947093541079745845105734361146728569598633588736255179018784714409208908108629112369280072229659793838123886432544139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_03ea20933dddaad7
  have hBridge10 : q11EdgeS002G024082F01AtanPositive.hi = N3.frac (8174224250053434287517603634052851134586908138774175558396395574889624289126080282821489592484526316312525160149247406001178585528105718149026746008967686178413173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6427c44fe231d232
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1675489792822 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8174224250048555575726575442931192306541009736947093541079745845105734361146728569598633588736255179018784714409208908108629112369280072229659793838123886432544139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2020318964914816830787677177231555780370054648799705291604792754033682343374484032173310352205239567397714474853231451039134617336470845788879417393967892858404864 rfl
  have hInt13 : (8174224250048555575726575442931192306541009736947093541079745845105734361146728569598633588736255179018784714409208908108629112369280072229659793838123886432544139 : Int) * 1099511627776 < ((1675489792822 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3343876418118320302337019448135920730343354902299828761833421557425854017371378637135130367875898884784841834364746504905897657461866740103677382606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G024082F01AtanPositive.lo) = N3.frac (1675489792822) 1099511627776 := root129_rdn_cert (1675489792822 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1675489792824 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8174224250053434287517603634052851134586908138774175558396395574889624289126080282821489592484526316312525160149247406001178585528105718149026746008967686178413173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2020323924685050470542909825930312302868526437787535259681941856362554705505369091780825143763438066492691920378270270565708867915902884720725723411404597911093247 rfl
  have hInt17 : (8174224250053434287517603634052851134586908138774175558396395574889624289126080282821489592484526316312525160149247406001178585528105718149026746008967686178413173 : Int) * 1099511627776 ≤ (1675489792824 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3343871458348086662581786799437164207844883113311998793756272455096981655240493577527615576317700385689864388839707685379323406882434701171831076588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G024082F01AtanPositive.hi) = N3.frac (1675489792824) 1099511627776 := root129_rup_cert (1675489792824 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082F01AtanValue.lo = N3.frac (837744896411) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G024082F01AtanValue.hi = N3.frac (209436224103) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675489792822 : Int) * 549755813888 = (837744896411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082F01AtanPositive.lo) = q11EdgeS002G024082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675489792824 : Int) * 137438953472 = (209436224103 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082F01AtanPositive.hi) = q11EdgeS002G024082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082F01 : EV := ⟨⟨((1843895740301 : Rat) / 1099511627776), ((921947870153 : Rat) / 549755813888)⟩, ⟨((2989603966593 : Rat) / 2199023255552), ((2989603966595 : Rat) / 2199023255552)⟩, ⟨((837744896411 : Rat) / 549755813888), ((209436224103 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G024082F01AtU_exact : edge q11EdgeS002G024082F01U q11EdgeS002G024082Y = q11EdgeS002G024082F01 := by
  refine q11Edge082_exact q11EdgeS002G024082F01U q11EdgeS002G024082Y q11EdgeS002G024082F01LogArgument q11EdgeS002G024082F01AtanArgument q11EdgeS002G024082F01LogValue q11EdgeS002G024082F01AtanValue q11EdgeS002G024082F01
    q11EdgeS002G024082F01LogArgument_exact q11EdgeS002G024082F01AtanArgument_exact q11EdgeS002G024082F01LogValue_exact q11EdgeS002G024082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F01U = N3.frac (195755426262317316701) (50322585762570245000) := rfl
  have hBridge5 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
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
  have hInt17 : 0 < (50322585762570245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50322585762570244999 rfl
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (195755426262317316701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195755426262317316701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082F01LogValue.lo = N3.frac (2989603966593) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G024082F01LogValue.hi = N3.frac (2989603966595) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2989603966593 : Int) * (2199023255552 : Int) = (2989603966593 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.lo) = N3.frac (2989603966593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2989603966595 : Int) * (2199023255552 : Int) = (2989603966595 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.hi) = N3.frac (2989603966595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082F01AtanValue.lo = N3.frac (837744896411) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G024082F01AtanValue.hi = N3.frac (209436224103) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2989603966593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (790580711041 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.lo) - (1 : Rat)) = N3.frac (790580711041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (195755426262317316701 : Int) * (790580711041 : Int) * (110660536371401944666986250240000 : Int) = (154760464084596869221843764395741 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.lo) - (1 : Rat))) = N3.frac (154760464084596869221843764395741) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (837744896411 : Int) * (86453544040157769271083008 : Int) = (24077139822285004446609375 : Int) * 10064517152514049 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082F01AtanValue.lo) = N3.frac (24077139822285004446609375) (86453544040157769271083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((154760464084596869221843764395741 : Int) * 86453544040157769271083008 + (24077139822285004446609375 : Int) * 110660536371401944666986250240000) * (110660536371401944666986250240000 : Int) = (185579203057121674913503764395741 : Int) * 110660536371401944666986250240000 * 86453544040157769271083008 := rfl
  have hBridge57 : ((q11EdgeS002G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F01AtanValue.lo)) = N3.frac (185579203057121674913503764395741) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2989603966595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (790580711043 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.hi) - (1 : Rat)) = N3.frac (790580711043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (195755426262317316701 : Int) * (790580711043 : Int) * (110660536371401944666986250240000 : Int) = (154760464084988380074368399029143 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.hi) - (1 : Rat))) = N3.frac (154760464084988380074368399029143) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21613386010039442317770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (209436224103 : Int) * (21613386010039442317770752 : Int) = (6019284955578436216546875 : Int) * 10064517152514049 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082F01AtanValue.hi) = N3.frac (6019284955578436216546875) (21613386010039442317770752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21613386010039442317770752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((154760464084988380074368399029143 : Int) * 21613386010039442317770752 + (6019284955578436216546875 : Int) * 110660536371401944666986250240000) * (110660536371401944666986250240000 : Int) = (185579203057549973503088399029143 : Int) * 110660536371401944666986250240000 * 21613386010039442317770752 := rfl
  have hBridge77 : ((q11EdgeS002G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F01AtanValue.hi)) = N3.frac (185579203057549973503088399029143) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110660536371401944666986250240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1843895740301 : Int) * 110660536371401944666986250240000 ≤ (185579203057121674913503764395741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56763246474377193391941029462016 rfl
  have hInt80 : (185579203057121674913503764395741 : Int) * 1099511627776 < ((1843895740301 : Int)+1) * 110660536371401944666986250240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53897289897024751275045220777983 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F01AtanValue.lo))) = N3.frac (1843895740301) 1099511627776 := root129_rdn_cert (1843895740301 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110660536371401944666986250240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1843895740306 : Int)-1) * 110660536371401944666986250240000 < (185579203057549973503088399029143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85040380397136000214054069075967 rfl
  have hInt84 : (185579203057549973503088399029143 : Int) * 1099511627776 ≤ (1843895740306 : Int) * 110660536371401944666986250240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25620155974265944452932181164032 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F01AtanValue.hi))) = N3.frac (1843895740306) 1099511627776 := root129_rup_cert (1843895740306 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082F01.g.lo = N3.frac (1843895740301) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1843895740301 : Int) * 1099511627776 = (1843895740301 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F01AtanValue.lo))) = q11EdgeS002G024082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082F01.g.hi = N3.frac (921947870153) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1843895740306 : Int) * 549755813888 = (921947870153 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F01AtanValue.hi))) = q11EdgeS002G024082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082F01.l.lo = N3.frac (2989603966593) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2989603966593 : Int) * 2199023255552 = (2989603966593 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.lo) = q11EdgeS002G024082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082F01.l.hi = N3.frac (2989603966595) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2989603966595 : Int) * 2199023255552 = (2989603966595 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F01LogValue.hi) = q11EdgeS002G024082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082F01.a.lo = N3.frac (837744896411) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837744896411 : Int) * 549755813888 = (837744896411 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G024082F01AtanValue.lo = q11EdgeS002G024082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082F01.a.hi = N3.frac (209436224103) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209436224103 : Int) * 137438953472 = (209436224103 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G024082F01AtanValue.hi = q11EdgeS002G024082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082F01_exact : edge (q11EdgeS002G024082X + frequencyEdge 1) q11EdgeS002G024082Y = q11EdgeS002G024082F01 := by
  rw [q11EdgeS002G024082F01U_exact]
  exact q11EdgeS002G024082F01AtU_exact

end Li2Lean.P0.Q11Data
end
