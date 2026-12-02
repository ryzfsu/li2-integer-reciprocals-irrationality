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
def q11EdgeS002G024082F04U : Rat := ((346723183550028051701 : Rat) / 50322585762570245000)
def q11EdgeS002G024082F04LogArgument : Rat := ((120301549610941174042874426223997928993401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082F04AtanArgument : Rat := ((346723183550028051701 : Rat) / 9196934265000000000)
theorem q11EdgeS002G024082F04U_exact : q11EdgeS002G024082X + frequencyEdge 4 = q11EdgeS002G024082F04U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 2 + (9 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (346723183550028051701 : Int) * 50322585762570245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G024082X + frequencyEdge 4) = N3.frac (346723183550028051701) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082F04U = N3.frac (346723183550028051701) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (346723183550028051701 : Int) * 50322585762570245000 = (346723183550028051701 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X + frequencyEdge 4) = q11EdgeS002G024082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082F04LogArgument_exact : q11EdgeS002G024082F04U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082F04LogArgument := by
  have hBridge1 : q11EdgeS002G024082F04U = N3.frac (346723183550028051701) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (346723183550028051701 : Int) * (346723183550028051701 : Int) * (2532362637831237526480028559360025000000 : Int) = (120216966011066442952649426223997928993401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082F04U * q11EdgeS002G024082F04U) = N3.frac (120216966011066442952649426223997928993401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04U ^ 2) = (q11EdgeS002G024082F04U * q11EdgeS002G024082F04U) := pow_two q11EdgeS002G024082F04U
  have hBridge8 : (q11EdgeS002G024082F04U ^ 2) = N3.frac (120216966011066442952649426223997928993401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((120216966011066442952649426223997928993401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (120301549610941174042874426223997928993401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082F04U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (120301549610941174042874426223997928993401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082F04LogArgument = N3.frac (120301549610941174042874426223997928993401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120301549610941174042874426223997928993401 : Int) * 2532362637831237526480028559360025000000 = (120301549610941174042874426223997928993401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082F04U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082F04AtanArgument_exact : q11EdgeS002G024082F04U / q11EdgeS002G024082Y = q11EdgeS002G024082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G024082F04U = N3.frac (346723183550028051701) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (346723183550028051701 : Int) * 10064517152514049 * (9196934265000000000 : Int) = (346723183550028051701 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082F04U / q11EdgeS002G024082Y) = N3.frac (346723183550028051701) (9196934265000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082F04AtanArgument = N3.frac (346723183550028051701) (9196934265000000000) := rfl
  have hInt10 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (346723183550028051701 : Int) * 9196934265000000000 = (346723183550028051701 : Int) * 9196934265000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082F04U / q11EdgeS002G024082Y) = q11EdgeS002G024082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082F04LogK : Int := 6
def q11EdgeS002G024082F04LogDown : Rat := ((816140964201 : Rat) / 1099511627776)
def q11EdgeS002G024082F04LogUp : Rat := ((408070482101 : Rat) / 549755813888)
def q11EdgeS002G024082F04LogY : Rat := ((-283370663575 : Rat) / 1915652591977)
theorem q11EdgeS002G024082F04LogK_exact : logRed q11EdgeS002G024082F04LogArgument = q11EdgeS002G024082F04LogK := by
  have hBridge1 : q11EdgeS002G024082F04LogArgument = N3.frac (120301549610941174042874426223997928993401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-150772889737770517358859682087939433399 : Int) * 120301549610941174042874426223997928993401 + (7162565109674523447810044607513590275134 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082F04LogArgument.num = (120301549610941174042874426223997928993401 : Int) ∧ q11EdgeS002G024082F04LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (-150772889737770517358859682087939433399) (7162565109674523447810044607513590275134) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 120301549610941174042874426223997928993401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (120301549610941174042874426223997928993401 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 120301549610941174042874426223997928993401 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (162071208821199201694721827799041600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120301549610941174042874426223997928993401 : Int) * 1 * (162071208821199201694721827799041600000000 : Int) = (120301549610941174042874426223997928993401 : Int) * 2532362637831237526480028559360025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082F04LogArgument / pow2z (6 : Int)) = N3.frac (120301549610941174042874426223997928993401) (162071208821199201694721827799041600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (162071208821199201694721827799041600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162071208821199201694721827799041599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (120301549610941174042874426223997928993401 : Int) * 3 ≤ (4 : Int) * 162071208821199201694721827799041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287380186451973284650264032524172613019797 rfl
  have hBridge42 : (q11EdgeS002G024082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (162071208821199201694721827799041600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162071208821199201694721827799041599999999 rfl
  have hInt45 : (2 : Int) * 162071208821199201694721827799041600000000 ≤ (120301549610941174042874426223997928993401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36762231190425118739179623073910586980203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 130 = 6 := rfl
  have he : (Nat.log2 q11EdgeS002G024082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 120301549610941174042874426223997928993401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS002G024082F04LogDown_exact : rdn (q11EdgeS002G024082F04LogArgument / pow2z q11EdgeS002G024082F04LogK) = q11EdgeS002G024082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G024082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F04LogArgument = N3.frac (120301549610941174042874426223997928993401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (162071208821199201694721827799041600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120301549610941174042874426223997928993401 : Int) * 1 * (162071208821199201694721827799041600000000 : Int) = (120301549610941174042874426223997928993401 : Int) * 2532362637831237526480028559360025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F04LogArgument / pow2z q11EdgeS002G024082F04LogK) = N3.frac (120301549610941174042874426223997928993401) (162071208821199201694721827799041600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (162071208821199201694721827799041600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816140964201 : Int) * 162071208821199201694721827799041600000000 ≤ (120301549610941174042874426223997928993401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146016691039633399119087014277437072306176 rfl
  have hInt18 : (120301549610941174042874426223997928993401 : Int) * 1099511627776 < ((816140964201 : Int)+1) * 162071208821199201694721827799041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16054517781565802575634813521604527693823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082F04LogArgument / pow2z q11EdgeS002G024082F04LogK)) = N3.frac (816140964201) 1099511627776 := root129_rdn_cert (816140964201 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082F04LogDown = N3.frac (816140964201) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816140964201 : Int) * 1099511627776 = (816140964201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082F04LogArgument / pow2z q11EdgeS002G024082F04LogK)) = q11EdgeS002G024082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082F04LogUp_exact : rup (q11EdgeS002G024082F04LogArgument / pow2z q11EdgeS002G024082F04LogK) = q11EdgeS002G024082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G024082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F04LogArgument = N3.frac (120301549610941174042874426223997928993401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (162071208821199201694721827799041600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120301549610941174042874426223997928993401 : Int) * 1 * (162071208821199201694721827799041600000000 : Int) = (120301549610941174042874426223997928993401 : Int) * 2532362637831237526480028559360025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F04LogArgument / pow2z q11EdgeS002G024082F04LogK) = N3.frac (120301549610941174042874426223997928993401) (162071208821199201694721827799041600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (162071208821199201694721827799041600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816140964202 : Int)-1) * 162071208821199201694721827799041600000000 < (120301549610941174042874426223997928993401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146016691039633399119087014277437072306175 rfl
  have hInt18 : (120301549610941174042874426223997928993401 : Int) * 1099511627776 ≤ (816140964202 : Int) * 162071208821199201694721827799041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16054517781565802575634813521604527693824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082F04LogArgument / pow2z q11EdgeS002G024082F04LogK)) = N3.frac (816140964202) 1099511627776 := root129_rup_cert (816140964202 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082F04LogUp = N3.frac (408070482101) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816140964202 : Int) * 549755813888 = (408070482101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082F04LogArgument / pow2z q11EdgeS002G024082F04LogK)) = q11EdgeS002G024082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082F04LogY_exact : logCoordinate q11EdgeS002G024082F04LogDown = q11EdgeS002G024082F04LogY := by
  have hBridge1 : q11EdgeS002G024082F04LogDown = N3.frac (816140964201) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816140964201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283370663575 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082F04LogDown - (1 : Rat)) = N3.frac (-283370663575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816140964201 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915652591977 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082F04LogDown + (1 : Rat)) = N3.frac (1915652591977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283370663575 : Int) * 1099511627776 * (1915652591977 : Int) = (-283370663575 : Int) * 1099511627776 * (1915652591977 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082F04LogDown - (1 : Rat)) / (q11EdgeS002G024082F04LogDown + (1 : Rat))) = N3.frac (-283370663575) (1915652591977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082F04LogDown = ((q11EdgeS002G024082F04LogDown - (1 : Rat)) / (q11EdgeS002G024082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082F04LogDown = N3.frac (-283370663575) (1915652591977) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt23 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283370663575 : Int) * 1915652591977 = (-283370663575 : Int) * 1915652591977 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082F04LogDown = q11EdgeS002G024082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082F04LogH0 : Rat := ((464621027424398496832176324094418248065681868438759818247880909187044445787245414948068632173951798726403625000782305204803132 : Rat) / 461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757)
def q11EdgeS002G024082F04LogH1 : Rat := ((42452196181744125647987839432493777791435674721824495710923824668534948782713764885702976718134603911 : Rat) / 125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733)
def q11EdgeS002G024082F04LogH2 : Rat := ((34792438202517982930254759746962155396337696119844094094172986942061257369952 : Rat) / 171239420088209186435006966661620567140530981513045515431890052636982890115385)
def q11EdgeS002G024082F04LogH3 : Rat := ((1356317362389162695106474944956148119595244853367759 : Rat) / 9332548184984801682149244128991059325186173454921813)
def q11EdgeS002G024082F04LogH4 : Rat := ((41089663781404605378479444 : Rat) / 363302760461671646032084371)
def q11EdgeS002G024082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082F04LogP1 : Rat := ((80298932974935831780625 : Rat) / 3669724853148198444768529)
def q11EdgeS002G024082F04LogP2 : Rat := ((6447918636913237071531567674779127758125390625 : Rat) / 13466880497813566640908000186134284740528388823841)
def q11EdgeS002G024082F04LogP3 : Rat := ((517760986453335633039593033744518357576879867717913817370617431640625 : Rat) / 49419746057203228408371418949962645639402880667545603299246768437801699889)
def q11EdgeS002G024082F04LogP4 : Rat := ((41575654748253057162062922493826603764872919875834919907089855803226809697076660308837890625 : Rat) / 181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281)
def q11EdgeS002G024082F04LogP5 : Rat := ((3338480714019044899660789163494412638449275764908617989342312185543840684103620224818693187002365994358062744140625 : Rat) / 665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649)
def q11EdgeS002G024082F04LogP6 : Rat := ((268076439093131204908540928563994748859702570371918187238985063392542438116623035514873064572374275423352922722822612667143344879150390625 : Rat) / 2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321)
theorem q11EdgeS002G024082F04LogH6_exact : hsum (q11EdgeS002G024082F04LogY ^ 2) 6 0 = q11EdgeS002G024082F04LogH6 := by
  have hBridge1 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt2 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge6 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge8 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082F04LogH5_exact : hsum (q11EdgeS002G024082F04LogY ^ 2) 5 1 = q11EdgeS002G024082F04LogH5 := by
  have hBridge1 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt2 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge6 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge8 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80298932974935831780625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3669724853148198444768529 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH6)) = q11EdgeS002G024082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 5 0 q11EdgeS002G024082F04LogH6 q11EdgeS002G024082F04LogH5 q11EdgeS002G024082F04LogH6_exact hBridge32
theorem q11EdgeS002G024082F04LogH4_exact : hsum (q11EdgeS002G024082F04LogY ^ 2) 4 2 = q11EdgeS002G024082F04LogH4 := by
  have hBridge1 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt2 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge6 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge8 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F04LogH4 = N3.frac (41089663781404605378479444) (363302760461671646032084371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40366973384630182892453819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80298932974935831780625 : Int) * (1 : Int) * (40366973384630182892453819 : Int) = (80298932974935831780625 : Int) * 3669724853148198444768529 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH5) = N3.frac (80298932974935831780625) (40366973384630182892453819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40366973384630182892453819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363302760461671646032084371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40366973384630182892453819 + (80298932974935831780625 : Int) * 9) * (363302760461671646032084371 : Int) = (41089663781404605378479444 : Int) * 9 * 40366973384630182892453819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH5)) = N3.frac (41089663781404605378479444) (363302760461671646032084371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363302760461671646032084371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363302760461671646032084371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41089663781404605378479444 : Int) * 363302760461671646032084371 = (41089663781404605378479444 : Int) * 363302760461671646032084371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH5)) = q11EdgeS002G024082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 4 1 q11EdgeS002G024082F04LogH5 q11EdgeS002G024082F04LogH4 q11EdgeS002G024082F04LogH5_exact hBridge32
theorem q11EdgeS002G024082F04LogH3_exact : hsum (q11EdgeS002G024082F04LogY ^ 2) 3 3 = q11EdgeS002G024082F04LogH3 := by
  have hBridge1 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt2 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge6 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge8 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F04LogH3 = N3.frac (1356317362389162695106474944956148119595244853367759) (9332548184984801682149244128991059325186173454921813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F04LogH4 = N3.frac (41089663781404605378479444) (363302760461671646032084371) := rfl
  have hInt19 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363302760461671646032084371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1333221169283543097449892018427294189312310493560259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80298932974935831780625 : Int) * (41089663781404605378479444 : Int) * (1333221169283543097449892018427294189312310493560259 : Int) = (3299456157945656808083275218407704326133479972500 : Int) * 3669724853148198444768529 * 363302760461671646032084371 := rfl
  have hBridge23 : ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH4) = N3.frac (3299456157945656808083275218407704326133479972500) (1333221169283543097449892018427294189312310493560259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1333221169283543097449892018427294189312310493560259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9332548184984801682149244128991059325186173454921813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1333221169283543097449892018427294189312310493560259 + (3299456157945656808083275218407704326133479972500 : Int) * 7) * (9332548184984801682149244128991059325186173454921813 : Int) = (1356317362389162695106474944956148119595244853367759 : Int) * 7 * 1333221169283543097449892018427294189312310493560259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH4)) = N3.frac (1356317362389162695106474944956148119595244853367759) (9332548184984801682149244128991059325186173454921813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9332548184984801682149244128991059325186173454921813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9332548184984801682149244128991059325186173454921813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1356317362389162695106474944956148119595244853367759 : Int) * 9332548184984801682149244128991059325186173454921813 = (1356317362389162695106474944956148119595244853367759 : Int) * 9332548184984801682149244128991059325186173454921813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH4)) = q11EdgeS002G024082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 3 2 q11EdgeS002G024082F04LogH4 q11EdgeS002G024082F04LogH3 q11EdgeS002G024082F04LogH4_exact hBridge32
theorem q11EdgeS002G024082F04LogH2_exact : hsum (q11EdgeS002G024082F04LogY ^ 2) 2 4 = q11EdgeS002G024082F04LogH2 := by
  have hBridge1 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt2 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge6 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge8 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F04LogH2 = N3.frac (34792438202517982930254759746962155396337696119844094094172986942061257369952) (171239420088209186435006966661620567140530981513045515431890052636982890115385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F04LogH3 = N3.frac (1356317362389162695106474944956148119595244853367759) (9332548184984801682149244128991059325186173454921813) := rfl
  have hInt19 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9332548184984801682149244128991059325186173454921813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34247884017641837287001393332324113428106196302609103086378010527396578023077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80298932974935831780625 : Int) * (1356317362389162695106474944956148119595244853367759 : Int) * (34247884017641837287001393332324113428106196302609103086378010527396578023077 : Int) = (108910836975229128650673282927608393646299963446998201558995282932935869375 : Int) * 3669724853148198444768529 * 9332548184984801682149244128991059325186173454921813 := rfl
  have hBridge23 : ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH3) = N3.frac (108910836975229128650673282927608393646299963446998201558995282932935869375) (34247884017641837287001393332324113428106196302609103086378010527396578023077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34247884017641837287001393332324113428106196302609103086378010527396578023077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (171239420088209186435006966661620567140530981513045515431890052636982890115385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34247884017641837287001393332324113428106196302609103086378010527396578023077 + (108910836975229128650673282927608393646299963446998201558995282932935869375 : Int) * 5) * (171239420088209186435006966661620567140530981513045515431890052636982890115385 : Int) = (34792438202517982930254759746962155396337696119844094094172986942061257369952 : Int) * 5 * 34247884017641837287001393332324113428106196302609103086378010527396578023077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH3)) = N3.frac (34792438202517982930254759746962155396337696119844094094172986942061257369952) (171239420088209186435006966661620567140530981513045515431890052636982890115385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (171239420088209186435006966661620567140530981513045515431890052636982890115385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171239420088209186435006966661620567140530981513045515431890052636982890115385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34792438202517982930254759746962155396337696119844094094172986942061257369952 : Int) * 171239420088209186435006966661620567140530981513045515431890052636982890115385 = (34792438202517982930254759746962155396337696119844094094172986942061257369952 : Int) * 171239420088209186435006966661620567140530981513045515431890052636982890115385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH3)) = q11EdgeS002G024082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 2 3 q11EdgeS002G024082F04LogH3 q11EdgeS002G024082F04LogH2 q11EdgeS002G024082F04LogH3_exact hBridge32
theorem q11EdgeS002G024082F04LogH1_exact : hsum (q11EdgeS002G024082F04LogY ^ 2) 1 5 = q11EdgeS002G024082F04LogH1 := by
  have hBridge1 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt2 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge6 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge8 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F04LogH1 = N3.frac (42452196181744125647987839432493777791435674721824495710923824668534948782713764885702976718134603911) (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F04LogH2 = N3.frac (34792438202517982930254759746962155396337696119844094094172986942061257369952) (171239420088209186435006966661620567140530981513045515431890052636982890115385) := rfl
  have hInt19 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171239420088209186435006966661620567140530981513045515431890052636982890115385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80298932974935831780625 : Int) * (34792438202517982930254759746962155396337696119844094094172986942061257369952 : Int) * (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 : Int) = (558759132651717683748310149597998196656794846823196688352277954879098815951740645957919316906156000 : Int) * 3669724853148198444768529 * 171239420088209186435006966661620567140530981513045515431890052636982890115385 := rfl
  have hBridge23 : ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH2) = N3.frac (558759132651717683748310149597998196656794846823196688352277954879098815951740645957919316906156000) (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 + (558759132651717683748310149597998196656794846823196688352277954879098815951740645957919316906156000 : Int) * 3) * (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 : Int) = (42452196181744125647987839432493777791435674721824495710923824668534948782713764885702976718134603911 : Int) * 3 * 125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH2)) = N3.frac (42452196181744125647987839432493777791435674721824495710923824668534948782713764885702976718134603911) (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42452196181744125647987839432493777791435674721824495710923824668534948782713764885702976718134603911 : Int) * 125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 = (42452196181744125647987839432493777791435674721824495710923824668534948782713764885702976718134603911 : Int) * 125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH2)) = q11EdgeS002G024082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 1 4 q11EdgeS002G024082F04LogH2 q11EdgeS002G024082F04LogH1 q11EdgeS002G024082F04LogH2_exact hBridge32
theorem q11EdgeS002G024082F04LogH0_exact : hsum (q11EdgeS002G024082F04LogY ^ 2) 0 6 = q11EdgeS002G024082F04LogH0 := by
  have hBridge1 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt2 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge6 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge8 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F04LogH0 = N3.frac (464621027424398496832176324094418248065681868438759818247880909187044445787245414948068632173951798726403625000782305204803132) (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F04LogH1 = N3.frac (42452196181744125647987839432493777791435674721824495710923824668534948782713764885702976718134603911) (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733) := rfl
  have hInt19 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80298932974935831780625 : Int) * (42452196181744125647987839432493777791435674721824495710923824668534948782713764885702976718134603911 : Int) * (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 : Int) = (3408866055836698382170213267780182252271000237275043603432895996048312137182945857913628297174458066066422086420460219024375 : Int) * 3669724853148198444768529 * 125680311147277223892718587848687338784336639625003897067714640140967549900286072719235172203685343733 := rfl
  have hBridge23 : ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH1) = N3.frac (3408866055836698382170213267780182252271000237275043603432895996048312137182945857913628297174458066066422086420460219024375) (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 + (3408866055836698382170213267780182252271000237275043603432895996048312137182945857913628297174458066066422086420460219024375 : Int) * 1) * (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 : Int) = (464621027424398496832176324094418248065681868438759818247880909187044445787245414948068632173951798726403625000782305204803132 : Int) * 1 * 461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH1)) = N3.frac (464621027424398496832176324094418248065681868438759818247880909187044445787245414948068632173951798726403625000782305204803132) (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (464621027424398496832176324094418248065681868438759818247880909187044445787245414948068632173951798726403625000782305204803132 : Int) * 461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 = (464621027424398496832176324094418248065681868438759818247880909187044445787245414948068632173951798726403625000782305204803132 : Int) * 461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082F04LogY ^ 2) * q11EdgeS002G024082F04LogH1)) = q11EdgeS002G024082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 0 5 q11EdgeS002G024082F04LogH1 q11EdgeS002G024082F04LogH0 q11EdgeS002G024082F04LogH1_exact hBridge32
theorem q11EdgeS002G024082F04LogP0_exact : (q11EdgeS002G024082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082F04LogP0 := by
  have hBridge1 : q11EdgeS002G024082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082F04LogP1_exact : (q11EdgeS002G024082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082F04LogP1 := by
  have hBridge1 : q11EdgeS002G024082F04LogP1 = N3.frac (80298932974935831780625) (3669724853148198444768529) := rfl
  have hBridge2 : q11EdgeS002G024082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt4 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge8 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge10 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80298932974935831780625 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1 * 3669724853148198444768529 := rfl
  have hBridge15 : (q11EdgeS002G024082F04LogP0 * (q11EdgeS002G024082F04LogY ^ 2)) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80298932974935831780625 : Int) * 3669724853148198444768529 = (80298932974935831780625 : Int) * 3669724853148198444768529 := rfl
  have hBridge19 : (q11EdgeS002G024082F04LogP0 * (q11EdgeS002G024082F04LogY ^ 2)) = q11EdgeS002G024082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 0 q11EdgeS002G024082F04LogP0 q11EdgeS002G024082F04LogP1 q11EdgeS002G024082F04LogP0_exact hBridge19
theorem q11EdgeS002G024082F04LogP2_exact : (q11EdgeS002G024082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082F04LogP2 := by
  have hBridge1 : q11EdgeS002G024082F04LogP2 = N3.frac (6447918636913237071531567674779127758125390625) (13466880497813566640908000186134284740528388823841) := rfl
  have hBridge2 : q11EdgeS002G024082F04LogP1 = N3.frac (80298932974935831780625) (3669724853148198444768529) := rfl
  have hBridge3 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt4 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge8 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge10 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge9.trans hBridge8
  have hInt11 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13466880497813566640908000186134284740528388823841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80298932974935831780625 : Int) * (80298932974935831780625 : Int) * (13466880497813566640908000186134284740528388823841 : Int) = (6447918636913237071531567674779127758125390625 : Int) * 3669724853148198444768529 * 3669724853148198444768529 := rfl
  have hBridge15 : (q11EdgeS002G024082F04LogP1 * (q11EdgeS002G024082F04LogY ^ 2)) = N3.frac (6447918636913237071531567674779127758125390625) (13466880497813566640908000186134284740528388823841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13466880497813566640908000186134284740528388823841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13466880497813566640908000186134284740528388823841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6447918636913237071531567674779127758125390625 : Int) * 13466880497813566640908000186134284740528388823841 = (6447918636913237071531567674779127758125390625 : Int) * 13466880497813566640908000186134284740528388823841 := rfl
  have hBridge19 : (q11EdgeS002G024082F04LogP1 * (q11EdgeS002G024082F04LogY ^ 2)) = q11EdgeS002G024082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 1 q11EdgeS002G024082F04LogP1 q11EdgeS002G024082F04LogP2 q11EdgeS002G024082F04LogP1_exact hBridge19
theorem q11EdgeS002G024082F04LogP3_exact : (q11EdgeS002G024082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082F04LogP3 := by
  have hBridge1 : q11EdgeS002G024082F04LogP3 = N3.frac (517760986453335633039593033744518357576879867717913817370617431640625) (49419746057203228408371418949962645639402880667545603299246768437801699889) := rfl
  have hBridge2 : q11EdgeS002G024082F04LogP2 = N3.frac (6447918636913237071531567674779127758125390625) (13466880497813566640908000186134284740528388823841) := rfl
  have hBridge3 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt4 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge8 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge10 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge9.trans hBridge8
  have hInt11 : (13466880497813566640908000186134284740528388823841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49419746057203228408371418949962645639402880667545603299246768437801699889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6447918636913237071531567674779127758125390625 : Int) * (80298932974935831780625 : Int) * (49419746057203228408371418949962645639402880667545603299246768437801699889 : Int) = (517760986453335633039593033744518357576879867717913817370617431640625 : Int) * 13466880497813566640908000186134284740528388823841 * 3669724853148198444768529 := rfl
  have hBridge15 : (q11EdgeS002G024082F04LogP2 * (q11EdgeS002G024082F04LogY ^ 2)) = N3.frac (517760986453335633039593033744518357576879867717913817370617431640625) (49419746057203228408371418949962645639402880667545603299246768437801699889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49419746057203228408371418949962645639402880667545603299246768437801699889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49419746057203228408371418949962645639402880667545603299246768437801699889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (517760986453335633039593033744518357576879867717913817370617431640625 : Int) * 49419746057203228408371418949962645639402880667545603299246768437801699889 = (517760986453335633039593033744518357576879867717913817370617431640625 : Int) * 49419746057203228408371418949962645639402880667545603299246768437801699889 := rfl
  have hBridge19 : (q11EdgeS002G024082F04LogP2 * (q11EdgeS002G024082F04LogY ^ 2)) = q11EdgeS002G024082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 2 q11EdgeS002G024082F04LogP2 q11EdgeS002G024082F04LogP3 q11EdgeS002G024082F04LogP2_exact hBridge19
theorem q11EdgeS002G024082F04LogP4_exact : (q11EdgeS002G024082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082F04LogP4 := by
  have hBridge1 : q11EdgeS002G024082F04LogP4 = N3.frac (41575654748253057162062922493826603764872919875834919907089855803226809697076660308837890625) (181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281) := rfl
  have hBridge2 : q11EdgeS002G024082F04LogP3 = N3.frac (517760986453335633039593033744518357576879867717913817370617431640625) (49419746057203228408371418949962645639402880667545603299246768437801699889) := rfl
  have hBridge3 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt4 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge8 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge10 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge9.trans hBridge8
  have hInt11 : (49419746057203228408371418949962645639402880667545603299246768437801699889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517760986453335633039593033744518357576879867717913817370617431640625 : Int) * (80298932974935831780625 : Int) * (181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281 : Int) = (41575654748253057162062922493826603764872919875834919907089855803226809697076660308837890625 : Int) * 49419746057203228408371418949962645639402880667545603299246768437801699889 * 3669724853148198444768529 := rfl
  have hBridge15 : (q11EdgeS002G024082F04LogP3 * (q11EdgeS002G024082F04LogY ^ 2)) = N3.frac (41575654748253057162062922493826603764872919875834919907089855803226809697076660308837890625) (181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41575654748253057162062922493826603764872919875834919907089855803226809697076660308837890625 : Int) * 181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281 = (41575654748253057162062922493826603764872919875834919907089855803226809697076660308837890625 : Int) * 181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281 := rfl
  have hBridge19 : (q11EdgeS002G024082F04LogP3 * (q11EdgeS002G024082F04LogY ^ 2)) = q11EdgeS002G024082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 3 q11EdgeS002G024082F04LogP3 q11EdgeS002G024082F04LogP4 q11EdgeS002G024082F04LogP3_exact hBridge19
theorem q11EdgeS002G024082F04LogP5_exact : (q11EdgeS002G024082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082F04LogP5 := by
  have hBridge1 : q11EdgeS002G024082F04LogP5 = N3.frac (3338480714019044899660789163494412638449275764908617989342312185543840684103620224818693187002365994358062744140625) (665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649) := rfl
  have hBridge2 : q11EdgeS002G024082F04LogP4 = N3.frac (41575654748253057162062922493826603764872919875834919907089855803226809697076660308837890625) (181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281) := rfl
  have hBridge3 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt4 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge8 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge10 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge9.trans hBridge8
  have hInt11 : (181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41575654748253057162062922493826603764872919875834919907089855803226809697076660308837890625 : Int) * (80298932974935831780625 : Int) * (665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649 : Int) = (3338480714019044899660789163494412638449275764908617989342312185543840684103620224818693187002365994358062744140625 : Int) * 181356870342391376468569390835046664912462683441564065032777258500674675180787983721840075329993281 * 3669724853148198444768529 := rfl
  have hBridge15 : (q11EdgeS002G024082F04LogP4 * (q11EdgeS002G024082F04LogY ^ 2)) = N3.frac (3338480714019044899660789163494412638449275764908617989342312185543840684103620224818693187002365994358062744140625) (665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3338480714019044899660789163494412638449275764908617989342312185543840684103620224818693187002365994358062744140625 : Int) * 665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649 = (3338480714019044899660789163494412638449275764908617989342312185543840684103620224818693187002365994358062744140625 : Int) * 665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649 := rfl
  have hBridge19 : (q11EdgeS002G024082F04LogP4 * (q11EdgeS002G024082F04LogY ^ 2)) = q11EdgeS002G024082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 4 q11EdgeS002G024082F04LogP4 q11EdgeS002G024082F04LogP5 q11EdgeS002G024082F04LogP4_exact hBridge19
theorem q11EdgeS002G024082F04LogP6_exact : (q11EdgeS002G024082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082F04LogP6 := by
  have hBridge1 : q11EdgeS002G024082F04LogP6 = N3.frac (268076439093131204908540928563994748859702570371918187238985063392542438116623035514873064572374275423352922722822612667143344879150390625) (2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321) := rfl
  have hBridge2 : q11EdgeS002G024082F04LogP5 = N3.frac (3338480714019044899660789163494412638449275764908617989342312185543840684103620224818693187002365994358062744140625) (665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649) := rfl
  have hBridge3 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hInt4 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge8 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge10 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge9.trans hBridge8
  have hInt11 : (665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3338480714019044899660789163494412638449275764908617989342312185543840684103620224818693187002365994358062744140625 : Int) * (80298932974935831780625 : Int) * (2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321 : Int) = (268076439093131204908540928563994748859702570371918187238985063392542438116623035514873064572374275423352922722822612667143344879150390625 : Int) * 665529814384649059812418630341469070437822320637063166875105358139965560822600965498059168653358355931222515027939170253649 * 3669724853148198444768529 := rfl
  have hBridge15 : (q11EdgeS002G024082F04LogP5 * (q11EdgeS002G024082F04LogY ^ 2)) = N3.frac (268076439093131204908540928563994748859702570371918187238985063392542438116623035514873064572374275423352922722822612667143344879150390625) (2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (268076439093131204908540928563994748859702570371918187238985063392542438116623035514873064572374275423352922722822612667143344879150390625 : Int) * 2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321 = (268076439093131204908540928563994748859702570371918187238985063392542438116623035514873064572374275423352922722822612667143344879150390625 : Int) * 2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321 := rfl
  have hBridge19 : (q11EdgeS002G024082F04LogP5 * (q11EdgeS002G024082F04LogY ^ 2)) = q11EdgeS002G024082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04LogY ^ 2) 5 q11EdgeS002G024082F04LogP5 q11EdgeS002G024082F04LogP6 q11EdgeS002G024082F04LogP5_exact hBridge19
def q11EdgeS002G024082F04LogPositive : QI := ⟨((1061262033919 : Rat) / 274877906944), ((4245048135751 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082F04LogPositive_exact : logPos q11EdgeS002G024082F04LogArgument q11EdgeS002G024082F04LogK = q11EdgeS002G024082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082F04LogArgument q11EdgeS002G024082F04LogK q11EdgeS002G024082F04LogDown q11EdgeS002G024082F04LogUp q11EdgeS002G024082F04LogY q11EdgeS002G024082F04LogH0 q11EdgeS002G024082F04LogP6 q11EdgeS002G024082F04LogPositive
    q11EdgeS002G024082F04LogDown_exact q11EdgeS002G024082F04LogUp_exact q11EdgeS002G024082F04LogY_exact q11EdgeS002G024082F04LogH0_exact q11EdgeS002G024082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F04LogDown = N3.frac (816140964201) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082F04LogUp = N3.frac (408070482101) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G024082F04LogY = N3.frac (-283370663575) (1915652591977) := rfl
  have hBridge7 : q11EdgeS002G024082F04LogH0 = N3.frac (464621027424398496832176324094418248065681868438759818247880909187044445787245414948068632173951798726403625000782305204803132) (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757) := rfl
  have hBridge8 : q11EdgeS002G024082F04LogP6 = N3.frac (268076439093131204908540928563994748859702570371918187238985063392542438116623035514873064572374275423352922722822612667143344879150390625) (2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816140964201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816140964200 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915652591977 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915652591976 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283370663575 : Int) * 1 < (0 : Int) * 1915652591977 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283370663574 rfl
  have hBridge16 : q11EdgeS002G024082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G024082F04LogY) = N3.frac (283370663575) (1915652591977) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283370663575) (1915652591977))
  have hInt18 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283370663575 : Int) * (464621027424398496832176324094418248065681868438759818247880909187044445787245414948068632173951798726403625000782305204803132 : Int) * (883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589 : Int) = (-131659968852150075192566340370039559907961231244337218946948407073907098395749846505210432463775316035165835089757141720003239792078316900 : Int) * 1915652591977 * 461212161368561798450006110826638065813410868201484774644448013190996133650062469090155003876777340660337202914361844985778757 := rfl
  have hBridge22 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0) = N3.frac (-131659968852150075192566340370039559907961231244337218946948407073907098395749846505210432463775316035165835089757141720003239792078316900) (883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-131659968852150075192566340370039559907961231244337218946948407073907098395749846505210432463775316035165835089757141720003239792078316900 : Int) * (883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589 : Int) = (-263319937704300150385132680740079119815922462488674437893896814147814196791499693010420864927550632070331670179514283440006479584156633800 : Int) * 1 * 883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0)) = N3.frac (-263319937704300150385132680740079119815922462488674437893896814147814196791499693010420864927550632070331670179514283440006479584156633800) (883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4678619972946389850768963277879454985255655262465955041288096084247671371065170138249514812735525451813319119519584169816546675105986676117345638184280265948617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283370663575 : Int) * (268076439093131204908540928563994748859702570371918187238985063392542438116623035514873064572374275423352922722822612667143344879150390625 : Int) * (4678619972946389850768963277879454985255655262465955041288096084247671371065170138249514812735525451813319119519584169816546675105986676117345638184280265948617 : Int) = (75964998434643660759472540112225863837189391943423591263522294523058191395455842811980372089767522039975331763381939548503610238049924373626708984375 : Int) * 1915652591977 * 2442311300358454039915608936673792254498279343710676046313851480077181946102545363303469670084890451903646420620596554122387759048745929698022612321 := rfl
  have hBridge32 : ((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) = N3.frac (75964998434643660759472540112225863837189391943423591263522294523058191395455842811980372089767522039975331763381939548503610238049924373626708984375) (4678619972946389850768963277879454985255655262465955041288096084247671371065170138249514812735525451813319119519584169816546675105986676117345638184280265948617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915652591977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283370663575 : Int) * (-283370663575 : Int) * (3669724853148198444768529 : Int) = (80298932974935831780625 : Int) * 1915652591977 * 1915652591977 := rfl
  have hBridge37 : (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) = N3.frac (80298932974935831780625) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G024082F04LogY ^ 2) = (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogY) := pow_two q11EdgeS002G024082F04LogY
  have hBridge39 : (q11EdgeS002G024082F04LogY ^ 2) = N3.frac (80298932974935831780625) (3669724853148198444768529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3669724853148198444768529 - (80298932974935831780625 : Int) * 1) * (3669724853148198444768529 : Int) = (3589425920173262612987904 : Int) * 1 * 3669724853148198444768529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2)) = N3.frac (3589425920173262612987904) (3669724853148198444768529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4678619972946389850768963277879454985255655262465955041288096084247671371065170138249514812735525451813319119519584169816546675105986676117345638184280265948617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3669724853148198444768529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4576244943030857806665135890955376042563132809223984976060333737646784517773498769698227158620706050944740050365432098424337655878189127651134250737998592212992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3589425920173262612987904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (75964998434643660759472540112225863837189391943423591263522294523058191395455842811980372089767522039975331763381939548503610238049924373626708984375 : Int) * 3669724853148198444768529 * (4576244943030857806665135890955376042563132809223984976060333737646784517773498769698227158620706050944740050365432098424337655878189127651134250737998592212992 : Int) = (75964998434643660759472540112225863837189391943423591263522294523058191395455842811980372089767522039975331763381939548503610238049924373626708984375 : Int) * 4678619972946389850768963277879454985255655262465955041288096084247671371065170138249514812735525451813319119519584169816546675105986676117345638184280265948617 * (3589425920173262612987904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2))) = N3.frac (75964998434643660759472540112225863837189391943423591263522294523058191395455842811980372089767522039975331763381939548503610238049924373626708984375) (4576244943030857806665135890955376042563132809223984976060333737646784517773498769698227158620706050944740050365432098424337655878189127651134250737998592212992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4576244943030857806665135890955376042563132809223984976060333737646784517773498769698227158620706050944740050365432098424337655878189127651134250737998592212992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2288122471515428903332567945477688021281566404611992488030166868823392258886749384849113579310353025472370025182716049212168827939094563825567125368999296106496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (75964998434643660759472540112225863837189391943423591263522294523058191395455842811980372089767522039975331763381939548503610238049924373626708984375 : Int) * (2288122471515428903332567945477688021281566404611992488030166868823392258886749384849113579310353025472370025182716049212168827939094563825567125368999296106496 : Int) = (75964998434643660759472540112225863837189391943423591263522294523058191395455842811980372089767522039975331763381939548503610238049924373626708984375 : Int) * 1 * 4576244943030857806665135890955376042563132809223984976060333737646784517773498769698227158620706050944740050365432098424337655878189127651134250737998592212992 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2)))) = N3.frac (75964998434643660759472540112225863837189391943423591263522294523058191395455842811980372089767522039975331763381939548503610238049924373626708984375) (2288122471515428903332567945477688021281566404611992488030166868823392258886749384849113579310353025472370025182716049212168827939094563825567125368999296106496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G024082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G024082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G024082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G024082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408070482101 : Int) * 1099511627776 - (816140964201 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G024082F04LogUp - q11EdgeS002G024082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816140964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816140964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816140964201 : Int) = (1 : Int) * 1099511627776 * (816140964201 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G024082F04LogUp - q11EdgeS002G024082F04LogDown) / q11EdgeS002G024082F04LogDown) = N3.frac (1) (816140964201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2288122471515428903332567945477688021281566404611992488030166868823392258886749384849113579310353025472370025182716049212168827939094563825567125368999296106496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-263319937704300150385132680740079119815922462488674437893896814147814196791499693010420864927550632070331670179514283440006479584156633800 : Int) * 2288122471515428903332567945477688021281566404611992488030166868823392258886749384849113579310353025472370025182716049212168827939094563825567125368999296106496 - (75964998434643660759472540112225863837189391943423591263522294523058191395455842811980372089767522039975331763381939548503610238049924373626708984375 : Int) * 883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589) * (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 : Int) = (-157527901633251873923528081354283924351877513344205839812376224984728110381201594524734795548744555263743828817798174053377913823115898851466184096378129901649825 : Int) * 883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589 * 2288122471515428903332567945477688021281566404611992488030166868823392258886749384849113579310353025472370025182716049212168827939094563825567125368999296106496 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2))))) = N3.frac (-157527901633251873923528081354283924351877513344205839812376224984728110381201594524734795548744555263743828817798174053377913823115898851466184096378129901649825) (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G024082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-157527901633251873923528081354283924351877513344205839812376224984728110381201594524734795548744555263743828817798174053377913823115898851466184096378129901649825 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576) * (252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000 : Int) = (973070104254501315229246728303263844579241008871065252982679708801069143020937384632835266228062135655503485783433786268601257389651022031024979108529224822856037335229839830251 : Int) * 528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2))))) + ((q11EdgeS002G024082F04LogK : Rat) * L2.lo)) = N3.frac (973070104254501315229246728303263844579241008871065252982679708801069143020937384632835266228062135655503485783433786268601257389651022031024979108529224822856037335229839830251) (252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2288122471515428903332567945477688021281566404611992488030166868823392258886749384849113579310353025472370025182716049212168827939094563825567125368999296106496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-263319937704300150385132680740079119815922462488674437893896814147814196791499693010420864927550632070331670179514283440006479584156633800 : Int) * 2288122471515428903332567945477688021281566404611992488030166868823392258886749384849113579310353025472370025182716049212168827939094563825567125368999296106496 + (75964998434643660759472540112225863837189391943423591263522294523058191395455842811980372089767522039975331763381939548503610238049924373626708984375 : Int) * 883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589) * (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 : Int) = (-157527901598156044646722710083407610820029164251424340734514525820980810311548710100034196169609623358271233635329570778695457751707230921487119035762590350868575 : Int) * 883522272376999796801458867256538332872314442517436236827538565061759630185327678800523878069244996153676075521739466705878956550915232589 * 2288122471515428903332567945477688021281566404611992488030166868823392258886749384849113579310353025472370025182716049212168827939094563825567125368999296106496 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2))))) = N3.frac (-157527901598156044646722710083407610820029164251424340734514525820980810311548710100034196169609623358271233635329570778695457751707230921487119035762590350868575) (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816140964201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-157527901598156044646722710083407610820029164251424340734514525820980810311548710100034196169609623358271233635329570778695457751707230921487119035762590350868575 : Int) * 816140964201 + (1 : Int) * 528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576) * (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 : Int) = (-157527901597508415972137653091858015301743333871587420879676618954303120467645729691396920555829682227352919159486723284800034238698722169389704911758240329007199 : Int) * 528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 * 816140964201 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2))))) + ((q11EdgeS002G024082F04LogUp - q11EdgeS002G024082F04LogDown) / q11EdgeS002G024082F04LogDown)) = N3.frac (-157527901597508415972137653091858015301743333871587420879676618954303120467645729691396920555829682227352919159486723284800034238698722169389704911758240329007199) (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G024082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-157527901597508415972137653091858015301743333871587420879676618954303120467645729691396920555829682227352919159486723284800034238698722169389704911758240329007199 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576) * (252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000 : Int) = (973070104271545124144652843838974319313620356979857793785728728169821246588998105130694790317747531699181665085284868146253704345961495056482621272827985541251681540209466020629 : Int) * 528556290920064076669823195405345932916041839465370264734968546698203611802839107900145236820691548884117475817207407368010999253930844243706005960238837400600576 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2))))) + ((q11EdgeS002G024082F04LogUp - q11EdgeS002G024082F04LogDown) / q11EdgeS002G024082F04LogDown)) + ((q11EdgeS002G024082F04LogK : Rat) * L2.hi)) = N3.frac (973070104271545124144652843838974319313620356979857793785728728169821246588998105130694790317747531699181665085284868146253704345961495056482621272827985541251681540209466020629) (252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245048135676 : Int) * 252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000 ≤ (973070104254501315229246728303263844579241008871065252982679708801069143020937384632835266228062135655503485783433786268601257389651022031024979108529224822856037335229839830251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20368215640505967490237050346259795484953614630031385012284270509467937693604570416137233985599162215716982126059081762398258366939154561013620034087634679590582847036536651776 rfl
  have hInt115 : (973070104254501315229246728303263844579241008871065252982679708801069143020937384632835266228062135655503485783433786268601257389651022031024979108529224822856037335229839830251 : Int) * 1099511627776 < ((4245048135676 : Int)+1) * 252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231667064072201588600033562086861853740301321333299010083049089541784242311869094773675062319433352778006637247838188138882621251672583760150513972526496008409417152963463348223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2))))) + ((q11EdgeS002G024082F04LogK : Rat) * L2.lo))) = N3.frac (4245048135676) 1099511627776 := root129_rdn_cert (4245048135676 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245048135751 : Int)-1) * 252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000 < (973070104271545124144652843838974319313620356979857793785728728169821246588998105130694790317747531699181665085284868146253704345961495056482621272827985541251681540209466020629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109623600981425993584358062146416020992322029590907658014793010659387015497447802004701723133018371150443433701957539590038118047142142201929734607363870772880780345552985391103 rfl
  have hInt119 : (973070104271545124144652843838974319313620356979857793785728728169821246588998105130694790317747531699181665085284868146253704345961495056482621272827985541251681540209466020629 : Int) * 1099511627776 ≤ (4245048135751 : Int) * 252035279712707556090270612433121649225254935963330395095333360051252180005473665189812296305032514993723619373897269901280879618611738321164134006614130688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142411678731281562505912550286705628232932906372422737080540349391865164508025863185110573172014143843280185671939730311242761571469596119234399399250259915119219654447014608896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2))))) + ((q11EdgeS002G024082F04LogUp - q11EdgeS002G024082F04LogDown) / q11EdgeS002G024082F04LogDown)) + ((q11EdgeS002G024082F04LogK : Rat) * L2.hi))) = N3.frac (4245048135751) 1099511627776 := root129_rup_cert (4245048135751 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G024082F04LogPositive.lo = N3.frac (1061262033919) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G024082F04LogPositive.hi = N3.frac (4245048135751) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245048135676 : Int) * 274877906944 = (1061262033919 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2))))) + ((q11EdgeS002G024082F04LogK : Rat) * L2.lo))) = q11EdgeS002G024082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245048135751 : Int) * 1099511627776 = (4245048135751 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G024082F04LogY * q11EdgeS002G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F04LogY) * q11EdgeS002G024082F04LogP6) / ((1 : Rat) - (q11EdgeS002G024082F04LogY ^ 2))))) + ((q11EdgeS002G024082F04LogUp - q11EdgeS002G024082F04LogDown) / q11EdgeS002G024082F04LogDown)) + ((q11EdgeS002G024082F04LogK : Rat) * L2.hi))) = q11EdgeS002G024082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G024082F04LogValue : QI := ⟨((1061262033919 : Rat) / 274877906944), ((4245048135751 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082F04LogValue_exact : logI q11EdgeS002G024082F04LogArgument = q11EdgeS002G024082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082F04LogArgument q11EdgeS002G024082F04LogK q11EdgeS002G024082F04LogPositive q11EdgeS002G024082F04LogValue q11EdgeS002G024082F04LogK_exact q11EdgeS002G024082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F04LogArgument = N3.frac (120301549610941174042874426223997928993401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (120301549610941174042874426223997928993401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120301549610941174042874426223997928993400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082F04LogPositive.lo = N3.frac (1061262033919) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G024082F04LogPositive.hi = N3.frac (4245048135751) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G024082F04LogValue.lo = N3.frac (1061262033919) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G024082F04LogValue.hi = N3.frac (4245048135751) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1061262033919 : Int) * 274877906944 = (1061262033919 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G024082F04LogPositive.lo = q11EdgeS002G024082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4245048135751 : Int) * 1099511627776 = (4245048135751 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G024082F04LogPositive.hi = q11EdgeS002G024082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082F04AtanMagnitude : Rat := ((346723183550028051701 : Rat) / 9196934265000000000)
def q11EdgeS002G024082F04AtanReduced : Rat := ((9196934265000000000 : Rat) / 346723183550028051701)
def q11EdgeS002G024082F04AtanRatio : Rat := ((9196934265000000000 : Rat) / 346723183550028051701)
def q11EdgeS002G024082F04AtanDown : Rat := ((29164868817 : Rat) / 1099511627776)
def q11EdgeS002G024082F04AtanUp : Rat := ((14582434409 : Rat) / 549755813888)
def q11EdgeS002G024082F04AtanIndex : Nat := 0
theorem q11EdgeS002G024082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082F04AtanArgument = q11EdgeS002G024082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082F04AtanArgument = N3.frac (346723183550028051701) (9196934265000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (0 : Int) * 9196934265000000000 ≤ (346723183550028051701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346723183550028051701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082F04AtanMagnitude = N3.frac (346723183550028051701) (9196934265000000000) := rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (346723183550028051701 : Int) * 9196934265000000000 = (346723183550028051701 : Int) * 9196934265000000000 := rfl
  have hBridge11 : q11EdgeS002G024082F04AtanArgument = q11EdgeS002G024082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082F04AtanMagnitude = q11EdgeS002G024082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G024082F04AtanMagnitude = N3.frac (346723183550028051701) (9196934265000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (1 : Int) * 9196934265000000000 < (346723183550028051701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337526249285028051700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9196934265000000000 * (346723183550028051701 : Int) = (9196934265000000000 : Int) * 1 * (346723183550028051701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082F04AtanMagnitude) = N3.frac (9196934265000000000) (346723183550028051701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082F04AtanReduced = N3.frac (9196934265000000000) (346723183550028051701) := rfl
  have hInt14 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9196934265000000000 : Int) * 346723183550028051701 = (9196934265000000000 : Int) * 346723183550028051701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082F04AtanMagnitude) = q11EdgeS002G024082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082F04AtanIndex_exact : atIdx q11EdgeS002G024082F04AtanReduced = q11EdgeS002G024082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G024082F04AtanReduced = N3.frac (9196934265000000000) (346723183550028051701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (346723183550028051701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346723183550028051700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9196934265000000000 : Int) * 8 < (1 : Int) * 346723183550028051701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273147709430028051700 rfl
  have hBridge13 : q11EdgeS002G024082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082F04AtanIndex]
theorem q11EdgeS002G024082F04AtanRatio_exact : (q11EdgeS002G024082F04AtanReduced - (q11EdgeS002G024082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082F04AtanReduced * ((q11EdgeS002G024082F04AtanIndex : Rat) / 4)) = q11EdgeS002G024082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G024082F04AtanReduced = N3.frac (9196934265000000000) (346723183550028051701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9196934265000000000 : Int) * 1 - (0 : Int) * 346723183550028051701) * (346723183550028051701 : Int) = (9196934265000000000 : Int) * 346723183550028051701 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082F04AtanReduced - ((q11EdgeS002G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (9196934265000000000) (346723183550028051701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9196934265000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 346723183550028051701 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082F04AtanReduced * ((q11EdgeS002G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082F04AtanReduced * ((q11EdgeS002G024082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9196934265000000000 : Int) * 1 * (346723183550028051701 : Int) = (9196934265000000000 : Int) * 346723183550028051701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082F04AtanReduced - ((q11EdgeS002G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082F04AtanReduced * ((q11EdgeS002G024082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9196934265000000000) (346723183550028051701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082F04AtanRatio = N3.frac (9196934265000000000) (346723183550028051701) := rfl
  have hInt35 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (346723183550028051701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9196934265000000000 : Int) * 346723183550028051701 = (9196934265000000000 : Int) * 346723183550028051701 := rfl
  have hBridge38 : ((q11EdgeS002G024082F04AtanReduced - ((q11EdgeS002G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082F04AtanReduced * ((q11EdgeS002G024082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082F04AtanDown_exact : rdn q11EdgeS002G024082F04AtanRatio = q11EdgeS002G024082F04AtanDown := by
  have hBridge1 : q11EdgeS002G024082F04AtanRatio = N3.frac (9196934265000000000) (346723183550028051701) := rfl
  have hInt2 : 0 < (346723183550028051701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29164868817 : Int) * 346723183550028051701 ≤ (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209839660110241292283 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 < ((29164868817 : Int)+1) * 346723183550028051701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136883523439786759417 rfl
  have hBridge5 : (rdn q11EdgeS002G024082F04AtanRatio) = N3.frac (29164868817) 1099511627776 := root129_rdn_cert (29164868817 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29164868817 : Int) * 1099511627776 = (29164868817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082F04AtanRatio) = q11EdgeS002G024082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082F04AtanUp_exact : rup q11EdgeS002G024082F04AtanRatio = q11EdgeS002G024082F04AtanUp := by
  have hBridge1 : q11EdgeS002G024082F04AtanRatio = N3.frac (9196934265000000000) (346723183550028051701) := rfl
  have hInt2 : 0 < (346723183550028051701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29164868818 : Int)-1) * 346723183550028051701 < (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209839660110241292282 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 ≤ (29164868818 : Int) * 346723183550028051701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136883523439786759418 rfl
  have hBridge5 : (rup q11EdgeS002G024082F04AtanRatio) = N3.frac (29164868818) 1099511627776 := root129_rup_cert (29164868818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082F04AtanUp = N3.frac (14582434409) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29164868818 : Int) * 549755813888 = (14582434409 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082F04AtanRatio) = q11EdgeS002G024082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082F04AtanH0 : Rat := ((141990448463700932726330521550050174140606780273740819618927558784002645204967432688263048363975416500705870722677966661211 : Rat) / (55 * 2 ^ 400))
def q11EdgeS002G024082F04AtanH1 : Rat := ((117429717450663850720203009122239147665917857783505572380771875540000900942108805582441468728280463 : Rat) / (165 * 2 ^ 320))
def q11EdgeS002G024082F04AtanH2 : Rat := ((19425555541355900392098478511626735446425454189944186157077985356733828251 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G024082F04AtanH3 : Rat := ((16067725399974286144437620391402086892544808763591 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G024082F04AtanH4 : Rat := ((13290528709602905550952535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G024082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082F04AtanP1 : Rat := ((850589573112818979489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G024082F04AtanP2 : Rat := ((723502621888247624192416658526939402701121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G024082F04AtanP3 : Rat := ((615403786297929827839140086578433430728114251438616681296307169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G024082F04AtanP4 : Rat := ((523456043879168610189456763420077969471041745637454622723204885466250165430854656641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G024082F04AtanP5 : Rat := ((445246252906507068413850484926783098675422536215471367229541689031429119422771495032816252648321116636449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G024082F04AtanP6 : Rat := ((378721820189828084117832198845731089788411966750309184427203682122878528839288430537049786145236739956117133134370116400794561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G024082F04AtanH6_exact : hsum (-q11EdgeS002G024082F04AtanDown ^ 2) 6 0 = q11EdgeS002G024082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge8 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (-850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082F04AtanH5_exact : hsum (-q11EdgeS002G024082F04AtanDown ^ 2) 5 1 = q11EdgeS002G024082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge8 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (-850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-850589573112818979489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH6)) = q11EdgeS002G024082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F04AtanDown ^ 2) 5 0 q11EdgeS002G024082F04AtanH6 q11EdgeS002G024082F04AtanH5 q11EdgeS002G024082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d70077dde6cb3812 : q11EdgeS002G024082F04AtanH4 = N3.frac (13290528709602905550952535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanH4_exact : hsum (-q11EdgeS002G024082F04AtanDown ^ 2) 4 2 = q11EdgeS002G024082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge8 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (-850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F04AtanH4 = N3.frac (13290528709602905550952535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d70077dde6cb3812
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-850589573112818979489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-850589573112818979489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH5) = N3.frac (-850589573112818979489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-850589573112818979489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290528709602905550952535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH5)) = N3.frac (13290528709602905550952535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290528709602905550952535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290528709602905550952535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH5)) = q11EdgeS002G024082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F04AtanDown ^ 2) 4 1 q11EdgeS002G024082F04AtanH5 q11EdgeS002G024082F04AtanH4 q11EdgeS002G024082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c049b1bbd37ce80e : q11EdgeS002G024082F04AtanH3 = N3.frac (16067725399974286144437620391402086892544808763591) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanH3_exact : hsum (-q11EdgeS002G024082F04AtanDown ^ 2) 3 3 = q11EdgeS002G024082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge8 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (-850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F04AtanH3 = N3.frac (16067725399974286144437620391402086892544808763591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c049b1bbd37ce80e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F04AtanH4 = N3.frac (13290528709602905550952535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d70077dde6cb3812
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-850589573112818979489 : Int) * (13290528709602905550952535 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1256087237949422257558966925289474810064172735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH4) = N3.frac (-1256087237949422257558966925289474810064172735) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1256087237949422257558966925289474810064172735 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067725399974286144437620391402086892544808763591 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH4)) = N3.frac (16067725399974286144437620391402086892544808763591) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067725399974286144437620391402086892544808763591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067725399974286144437620391402086892544808763591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH4)) = q11EdgeS002G024082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F04AtanDown ^ 2) 3 2 q11EdgeS002G024082F04AtanH4 q11EdgeS002G024082F04AtanH3 q11EdgeS002G024082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f2b54bd852716787 : q11EdgeS002G024082F04AtanH2 = N3.frac (19425555541355900392098478511626735446425454189944186157077985356733828251) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanH2_exact : hsum (-q11EdgeS002G024082F04AtanDown ^ 2) 2 4 = q11EdgeS002G024082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge8 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (-850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F04AtanH2 = N3.frac (19425555541355900392098478511626735446425454189944186157077985356733828251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2b54bd852716787
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F04AtanH3 = N3.frac (16067725399974286144437620391402086892544808763591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c049b1bbd37ce80e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-850589573112818979489 : Int) * (16067725399974286144437620391402086892544808763591 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-1952434241265446663558799309073645535373735137524476451936571496997857 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH3) = N3.frac (-1952434241265446663558799309073645535373735137524476451936571496997857) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-1952434241265446663558799309073645535373735137524476451936571496997857 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19425555541355900392098478511626735446425454189944186157077985356733828251 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH3)) = N3.frac (19425555541355900392098478511626735446425454189944186157077985356733828251) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19425555541355900392098478511626735446425454189944186157077985356733828251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19425555541355900392098478511626735446425454189944186157077985356733828251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH3)) = q11EdgeS002G024082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F04AtanDown ^ 2) 2 3 q11EdgeS002G024082F04AtanH3 q11EdgeS002G024082F04AtanH2 q11EdgeS002G024082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5c152971e2015b5f : q11EdgeS002G024082F04AtanH1 = N3.frac (117429717450663850720203009122239147665917857783505572380771875540000900942108805582441468728280463) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanH1_exact : hsum (-q11EdgeS002G024082F04AtanDown ^ 2) 1 5 = q11EdgeS002G024082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge8 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (-850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F04AtanH1 = N3.frac (117429717450663850720203009122239147665917857783505572380771875540000900942108805582441468728280463) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c152971e2015b5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F04AtanH2 = N3.frac (19425555541355900392098478511626735446425454189944186157077985356733828251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2b54bd852716787
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-850589573112818979489 : Int) * (19425555541355900392098478511626735446425454189944186157077985356733828251 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-16523174995401270507728239028739545743630315370109988771804296740394658608808222940482017743739 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH2) = N3.frac (-16523174995401270507728239028739545743630315370109988771804296740394658608808222940482017743739) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-16523174995401270507728239028739545743630315370109988771804296740394658608808222940482017743739 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117429717450663850720203009122239147665917857783505572380771875540000900942108805582441468728280463 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH2)) = N3.frac (117429717450663850720203009122239147665917857783505572380771875540000900942108805582441468728280463) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117429717450663850720203009122239147665917857783505572380771875540000900942108805582441468728280463 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117429717450663850720203009122239147665917857783505572380771875540000900942108805582441468728280463 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH2)) = q11EdgeS002G024082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F04AtanDown ^ 2) 1 4 q11EdgeS002G024082F04AtanH2 q11EdgeS002G024082F04AtanH1 q11EdgeS002G024082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_692596327467e75b : q11EdgeS002G024082F04AtanH0 = N3.frac (141990448463700932726330521550050174140606780273740819618927558784002645204967432688263048363975416500705870722677966661211) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanH0_exact : hsum (-q11EdgeS002G024082F04AtanDown ^ 2) 0 6 = q11EdgeS002G024082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge8 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (-850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F04AtanH0 = N3.frac (141990448463700932726330521550050174140606780273740819618927558784002645204967432688263048363975416500705870722677966661211) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_692596327467e75b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F04AtanH1 = N3.frac (117429717450663850720203009122239147665917857783505572380771875540000900942108805582441468728280463) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c152971e2015b5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-850589573112818979489 : Int) * (117429717450663850720203009122239147665917857783505572380771875540000900942108805582441468728280463 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-33294831079039704745032910115478947527038331866473586758705825732974005958833016367446066432164228268803735823145474469 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH1) = N3.frac (-33294831079039704745032910115478947527038331866473586758705825732974005958833016367446066432164228268803735823145474469) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-33294831079039704745032910115478947527038331866473586758705825732974005958833016367446066432164228268803735823145474469 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141990448463700932726330521550050174140606780273740819618927558784002645204967432688263048363975416500705870722677966661211 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH1)) = N3.frac (141990448463700932726330521550050174140606780273740819618927558784002645204967432688263048363975416500705870722677966661211) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141990448463700932726330521550050174140606780273740819618927558784002645204967432688263048363975416500705870722677966661211 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141990448463700932726330521550050174140606780273740819618927558784002645204967432688263048363975416500705870722677966661211 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082F04AtanDown ^ 2)) * q11EdgeS002G024082F04AtanH1)) = q11EdgeS002G024082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F04AtanDown ^ 2) 0 5 q11EdgeS002G024082F04AtanH1 q11EdgeS002G024082F04AtanH0 q11EdgeS002G024082F04AtanH1_exact hBridge33
theorem q11EdgeS002G024082F04AtanP0_exact : (q11EdgeS002G024082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G024082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6db274fbba93335a : q11EdgeS002G024082F04AtanP1 = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanP1_exact : (q11EdgeS002G024082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G024082F04AtanP1 = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6db274fbba93335a
  have hBridge2 : q11EdgeS002G024082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge10 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (850589573112818979489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F04AtanP0 * (q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (850589573112818979489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (850589573112818979489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F04AtanP0 * (q11EdgeS002G024082F04AtanDown ^ 2)) = q11EdgeS002G024082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04AtanDown ^ 2) 0 q11EdgeS002G024082F04AtanP0 q11EdgeS002G024082F04AtanP1 q11EdgeS002G024082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d26bc51f8139cbce : q11EdgeS002G024082F04AtanP2 = N3.frac (723502621888247624192416658526939402701121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanP2_exact : (q11EdgeS002G024082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G024082F04AtanP2 = N3.frac (723502621888247624192416658526939402701121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d26bc51f8139cbce
  have hBridge2 : q11EdgeS002G024082F04AtanP1 = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6db274fbba93335a
  have hBridge3 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge10 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (850589573112818979489 : Int) * (850589573112818979489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (723502621888247624192416658526939402701121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F04AtanP1 * (q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (723502621888247624192416658526939402701121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (723502621888247624192416658526939402701121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (723502621888247624192416658526939402701121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F04AtanP1 * (q11EdgeS002G024082F04AtanDown ^ 2)) = q11EdgeS002G024082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04AtanDown ^ 2) 1 q11EdgeS002G024082F04AtanP1 q11EdgeS002G024082F04AtanP2 q11EdgeS002G024082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_97b0a1a2219238de : q11EdgeS002G024082F04AtanP3 = N3.frac (615403786297929827839140086578433430728114251438616681296307169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanP3_exact : (q11EdgeS002G024082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G024082F04AtanP3 = N3.frac (615403786297929827839140086578433430728114251438616681296307169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97b0a1a2219238de
  have hBridge2 : q11EdgeS002G024082F04AtanP2 = N3.frac (723502621888247624192416658526939402701121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d26bc51f8139cbce
  have hBridge3 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge10 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (723502621888247624192416658526939402701121 : Int) * (850589573112818979489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (615403786297929827839140086578433430728114251438616681296307169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F04AtanP2 * (q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (615403786297929827839140086578433430728114251438616681296307169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (615403786297929827839140086578433430728114251438616681296307169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (615403786297929827839140086578433430728114251438616681296307169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F04AtanP2 * (q11EdgeS002G024082F04AtanDown ^ 2)) = q11EdgeS002G024082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04AtanDown ^ 2) 2 q11EdgeS002G024082F04AtanP2 q11EdgeS002G024082F04AtanP3 q11EdgeS002G024082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_21df49084b3978fb : q11EdgeS002G024082F04AtanP4 = N3.frac (523456043879168610189456763420077969471041745637454622723204885466250165430854656641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanP4_exact : (q11EdgeS002G024082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G024082F04AtanP4 = N3.frac (523456043879168610189456763420077969471041745637454622723204885466250165430854656641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_21df49084b3978fb
  have hBridge2 : q11EdgeS002G024082F04AtanP3 = N3.frac (615403786297929827839140086578433430728114251438616681296307169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97b0a1a2219238de
  have hBridge3 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge10 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (615403786297929827839140086578433430728114251438616681296307169 : Int) * (850589573112818979489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (523456043879168610189456763420077969471041745637454622723204885466250165430854656641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F04AtanP3 * (q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (523456043879168610189456763420077969471041745637454622723204885466250165430854656641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (523456043879168610189456763420077969471041745637454622723204885466250165430854656641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (523456043879168610189456763420077969471041745637454622723204885466250165430854656641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F04AtanP3 * (q11EdgeS002G024082F04AtanDown ^ 2)) = q11EdgeS002G024082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04AtanDown ^ 2) 3 q11EdgeS002G024082F04AtanP3 q11EdgeS002G024082F04AtanP4 q11EdgeS002G024082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c03289bd04c7df7a : q11EdgeS002G024082F04AtanP5 = N3.frac (445246252906507068413850484926783098675422536215471367229541689031429119422771495032816252648321116636449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanP5_exact : (q11EdgeS002G024082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G024082F04AtanP5 = N3.frac (445246252906507068413850484926783098675422536215471367229541689031429119422771495032816252648321116636449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c03289bd04c7df7a
  have hBridge2 : q11EdgeS002G024082F04AtanP4 = N3.frac (523456043879168610189456763420077969471041745637454622723204885466250165430854656641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_21df49084b3978fb
  have hBridge3 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge10 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (523456043879168610189456763420077969471041745637454622723204885466250165430854656641 : Int) * (850589573112818979489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (445246252906507068413850484926783098675422536215471367229541689031429119422771495032816252648321116636449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F04AtanP4 * (q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (445246252906507068413850484926783098675422536215471367229541689031429119422771495032816252648321116636449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (445246252906507068413850484926783098675422536215471367229541689031429119422771495032816252648321116636449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (445246252906507068413850484926783098675422536215471367229541689031429119422771495032816252648321116636449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F04AtanP4 * (q11EdgeS002G024082F04AtanDown ^ 2)) = q11EdgeS002G024082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04AtanDown ^ 2) 4 q11EdgeS002G024082F04AtanP4 q11EdgeS002G024082F04AtanP5 q11EdgeS002G024082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_abfa7dd587974b49 : q11EdgeS002G024082F04AtanP6 = N3.frac (378721820189828084117832198845731089788411966750309184427203682122878528839288430537049786145236739956117133134370116400794561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanP6_exact : (q11EdgeS002G024082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G024082F04AtanP6 = N3.frac (378721820189828084117832198845731089788411966750309184427203682122878528839288430537049786145236739956117133134370116400794561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_abfa7dd587974b49
  have hBridge2 : q11EdgeS002G024082F04AtanP5 = N3.frac (445246252906507068413850484926783098675422536215471367229541689031429119422771495032816252648321116636449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c03289bd04c7df7a
  have hBridge3 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29164868817 : Int) * (29164868817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (850589573112818979489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F04AtanDown ^ 2) = (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanDown) := pow_two q11EdgeS002G024082F04AtanDown
  have hBridge10 : (q11EdgeS002G024082F04AtanDown ^ 2) = N3.frac (850589573112818979489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (445246252906507068413850484926783098675422536215471367229541689031429119422771495032816252648321116636449 : Int) * (850589573112818979489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (378721820189828084117832198845731089788411966750309184427203682122878528839288430537049786145236739956117133134370116400794561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F04AtanP5 * (q11EdgeS002G024082F04AtanDown ^ 2)) = N3.frac (378721820189828084117832198845731089788411966750309184427203682122878528839288430537049786145236739956117133134370116400794561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (378721820189828084117832198845731089788411966750309184427203682122878528839288430537049786145236739956117133134370116400794561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (378721820189828084117832198845731089788411966750309184427203682122878528839288430537049786145236739956117133134370116400794561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F04AtanP5 * (q11EdgeS002G024082F04AtanDown ^ 2)) = q11EdgeS002G024082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F04AtanDown ^ 2) 5 q11EdgeS002G024082F04AtanP5 q11EdgeS002G024082F04AtanP6 q11EdgeS002G024082F04AtanP5_exact hBridge19
def q11EdgeS002G024082F04AtanSeries : QI := ⟨((65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921 : Rat) / (715 * 2 ^ 520)), ((65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G024082F04AtanShifted : QI := ⟨((65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921 : Rat) / (715 * 2 ^ 520)), ((65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G024082F04AtanPositive : QI := ⟨((72286823909509987875401147293620767288257086086937401681823954518914711424862617458505795746712853467280318446845734828932219814129779239210654783879332945743934822666999989 : Rat) / (13637542724609375 * 2 ^ 520)), ((72286823909552560854888790558493474744408112879166886673161343380276086972134456719385848963631645178622285996034067138122948988356216244616367063577094909659282419323234123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS002G024082F04AtanValue : QI := ⟨((1697950794523 : Rat) / 1099511627776), ((1697950794525 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a44befaf21c6737b : q11EdgeS002G024082F04AtanSeries.lo = N3.frac (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_624245507b210591 : q11EdgeS002G024082F04AtanSeries.hi = N3.frac (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanSeries_exact : atser q11EdgeS002G024082F04AtanRatio = q11EdgeS002G024082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082F04AtanRatio q11EdgeS002G024082F04AtanDown q11EdgeS002G024082F04AtanUp q11EdgeS002G024082F04AtanH0 q11EdgeS002G024082F04AtanP6 q11EdgeS002G024082F04AtanSeries
    q11EdgeS002G024082F04AtanDown_exact q11EdgeS002G024082F04AtanUp_exact q11EdgeS002G024082F04AtanH0_exact q11EdgeS002G024082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F04AtanDown = N3.frac (29164868817) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082F04AtanUp = N3.frac (14582434409) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G024082F04AtanH0 = N3.frac (141990448463700932726330521550050174140606780273740819618927558784002645204967432688263048363975416500705870722677966661211) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_692596327467e75b
  have hBridge7 : q11EdgeS002G024082F04AtanP6 = N3.frac (378721820189828084117832198845731089788411966750309184427203682122878528839288430537049786145236739956117133134370116400794561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_abfa7dd587974b49
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29164868817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29164868817 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (29164868817 : Int) * (141990448463700932726330521550050174140606780273740819618927558784002645204967432688263048363975416500705870722677966661211 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (4141132802710836889283971822790404828578802459464394354044082182161493185583869251110469461123869490856023907528663884610518297357387 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanH0) = N3.frac (4141132802710836889283971822790404828578802459464394354044082182161493185583869251110469461123869490856023907528663884610518297357387) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29164868817 : Int) * (378721820189828084117832198845731089788411966750309184427203682122878528839288430537049786145236739956117133134370116400794561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11045372203971798111079017249754406054137483297025733158009654675253120368023798352238873871123733630228898524550028478754193566132104337 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanP6) = N3.frac (11045372203971798111079017249754406054137483297025733158009654675253120368023798352238873871123733630228898524550028478754193566132104337) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11045372203971798111079017249754406054137483297025733158009654675253120368023798352238873871123733630228898524550028478754193566132104337 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11045372203971798111079017249754406054137483297025733158009654675253120368023798352238873871123733630228898524550028478754193566132104337 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanP6) / (13 : Rat)) = N3.frac (11045372203971798111079017249754406054137483297025733158009654675253120368023798352238873871123733630228898524550028478754193566132104337) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((4141132802710836889283971822790404828578802459464394354044082182161493185583869251110469461123869490856023907528663884610518297357387 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11045372203971798111079017249754406054137483297025733158009654675253120368023798352238873871123733630228898524550028478754193566132104337 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanH0) - ((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanP6) / (13 : Rat))) = N3.frac (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((4141132802710836889283971822790404828578802459464394354044082182161493185583869251110469461123869490856023907528663884610518297357387 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11045372203971798111079017249754406054137483297025733158009654675253120368023798352238873871123733630228898524550028478754193566132104337 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (65082190779452924265221847014490063243717936501246078835750932433648366940503314980095773411808633949136837025670745088666391538646518519645738455056111325991 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanH0) + ((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanP6) / (13 : Rat))) = N3.frac (65082190779452924265221847014490063243717936501246078835750932433648366940503314980095773411808633949136837025670745088666391538646518519645738455056111325991) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14582434409 : Int) * 1099511627776 - (29164868817 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G024082F04AtanUp - q11EdgeS002G024082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((65082190779452924265221847014490063243717936501246078835750932433648366940503314980095773411808633949136837025670745088666391538646518519645738455056111325991 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanH0) + ((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G024082F04AtanUp - q11EdgeS002G024082F04AtanDown)) = N3.frac (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082F04AtanSeries.lo = N3.frac (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a44befaf21c6737b
  have hBridge52 : q11EdgeS002G024082F04AtanSeries.hi = N3.frac (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_624245507b210591
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanH0) - ((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanP6) / (13 : Rat))) = q11EdgeS002G024082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanH0) + ((q11EdgeS002G024082F04AtanDown * q11EdgeS002G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G024082F04AtanUp - q11EdgeS002G024082F04AtanDown)) = q11EdgeS002G024082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ffff2c45cdf2ccc0 : q11EdgeS002G024082F04AtanShifted.lo = N3.frac (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_646fcbd481eaca24 : q11EdgeS002G024082F04AtanShifted.hi = N3.frac (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanShifted_exact : atanS q11EdgeS002G024082F04AtanReduced = q11EdgeS002G024082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082F04AtanReduced q11EdgeS002G024082F04AtanRatio q11EdgeS002G024082F04AtanIndex q11EdgeS002G024082F04AtanSeries q11EdgeS002G024082F04AtanShifted
    q11EdgeS002G024082F04AtanIndex_exact q11EdgeS002G024082F04AtanRatio_exact q11EdgeS002G024082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F04AtanSeries.lo = N3.frac (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a44befaf21c6737b
  have hBridge5 : q11EdgeS002G024082F04AtanSeries.hi = N3.frac (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_624245507b210591
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082F04AtanSeries.lo) = N3.frac (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082F04AtanSeries.hi) = N3.frac (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082F04AtanShifted.lo = N3.frac (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffff2c45cdf2ccc0
  have hBridge17 : q11EdgeS002G024082F04AtanShifted.hi = N3.frac (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_646fcbd481eaca24
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082F04AtanSeries.lo) = q11EdgeS002G024082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082F04AtanSeries.hi) = q11EdgeS002G024082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6530bd8adfeb26b5 : q11EdgeS002G024082F04AtanPositive.lo = N3.frac (72286823909509987875401147293620767288257086086937401681823954518914711424862617458505795746712853467280318446845734828932219814129779239210654783879332945743934822666999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b5d5c8b9df5064f : q11EdgeS002G024082F04AtanPositive.hi = N3.frac (72286823909552560854888790558493474744408112879166886673161343380276086972134456719385848963631645178622285996034067138122948988356216244616367063577094909659282419323234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F04AtanPositive_exact : atanP q11EdgeS002G024082F04AtanMagnitude = q11EdgeS002G024082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082F04AtanMagnitude q11EdgeS002G024082F04AtanReduced q11EdgeS002G024082F04AtanShifted q11EdgeS002G024082F04AtanPositive
    q11EdgeS002G024082F04AtanReduced_exact q11EdgeS002G024082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F04AtanMagnitude = N3.frac (346723183550028051701) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (1 : Int) * 9196934265000000000 < (346723183550028051701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337526249285028051700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082F04AtanShifted.lo = N3.frac (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffff2c45cdf2ccc0
  have hBridge24 : q11EdgeS002G024082F04AtanShifted.hi = N3.frac (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_646fcbd481eaca24
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (65082190781684974478697781459927905263020050409856326507756386806512664166635455773351905830194652812827233785050021344418197274016763822256429579050108801831 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72286823909509987875401147293620767288257086086937401681823954518914711424862617458505795746712853467280318446845734828932219814129779239210654783879332945743934822666999989 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082F04AtanShifted.hi) = N3.frac (72286823909509987875401147293620767288257086086937401681823954518914711424862617458505795746712853467280318446845734828932219814129779239210654783879332945743934822666999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (65082190779452924264006856072053165451499244603773094169795809270975536293122252965817930171326016130390560899847134389341212700946015386982777162781579848921 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72286823909552560854888790558493474744408112879166886673161343380276086972134456719385848963631645178622285996034067138122948988356216244616367063577094909659282419323234123 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082F04AtanShifted.lo) = N3.frac (72286823909552560854888790558493474744408112879166886673161343380276086972134456719385848963631645178622285996034067138122948988356216244616367063577094909659282419323234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082F04AtanPositive.lo = N3.frac (72286823909509987875401147293620767288257086086937401681823954518914711424862617458505795746712853467280318446845734828932219814129779239210654783879332945743934822666999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6530bd8adfeb26b5
  have hBridge46 : q11EdgeS002G024082F04AtanPositive.hi = N3.frac (72286823909552560854888790558493474744408112879166886673161343380276086972134456719385848963631645178622285996034067138122948988356216244616367063577094909659282419323234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b5d5c8b9df5064f
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (72286823909509987875401147293620767288257086086937401681823954518914711424862617458505795746712853467280318446845734828932219814129779239210654783879332945743934822666999989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72286823909509987875401147293620767288257086086937401681823954518914711424862617458505795746712853467280318446845734828932219814129779239210654783879332945743934822666999989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082F04AtanShifted.hi) = q11EdgeS002G024082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (72286823909552560854888790558493474744408112879166886673161343380276086972134456719385848963631645178622285996034067138122948988356216244616367063577094909659282419323234123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72286823909552560854888790558493474744408112879166886673161343380276086972134456719385848963631645178622285996034067138122948988356216244616367063577094909659282419323234123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082F04AtanShifted.lo) = q11EdgeS002G024082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082F04AtanValue_exact : atanI q11EdgeS002G024082F04AtanArgument = q11EdgeS002G024082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082F04AtanArgument q11EdgeS002G024082F04AtanMagnitude q11EdgeS002G024082F04AtanPositive q11EdgeS002G024082F04AtanValue
    q11EdgeS002G024082F04AtanMagnitude_exact q11EdgeS002G024082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F04AtanArgument = N3.frac (346723183550028051701) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (0 : Int) * 9196934265000000000 ≤ (346723183550028051701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346723183550028051701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082F04AtanPositive.lo = N3.frac (72286823909509987875401147293620767288257086086937401681823954518914711424862617458505795746712853467280318446845734828932219814129779239210654783879332945743934822666999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6530bd8adfeb26b5
  have hBridge10 : q11EdgeS002G024082F04AtanPositive.hi = N3.frac (72286823909552560854888790558493474744408112879166886673161343380276086972134456719385848963631645178622285996034067138122948988356216244616367063577094909659282419323234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b5d5c8b9df5064f
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1697950794523 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (72286823909509987875401147293620767288257086086937401681823954518914711424862617458505795746712853467280318446845734828932219814129779239210654783879332945743934822666999989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4668242542658520470372397180079457977788805445395788546591461331439256451059152370459756822785719669852788705518337126633248118027674665212168298815501749843059503964094464 rfl
  have hInt13 : (72286823909509987875401147293620767288257086086937401681823954518914711424862617458505795746712853467280318446845734828932219814129779239210654783879332945743934822666999989 : Int) * 1099511627776 < ((1697950794523 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42141243150256308270816215484555209898909175813020037943019605232335456837527693764371005497474709777404890877505771888798558650578486455450429645712575050156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS002G024082F04AtanPositive.lo) = N3.frac (1697950794523) 1099511627776 := root129_rdn_cert (1697950794523 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1697950794525 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (72286823909552560854888790558493474744408112879166886673161343380276086972134456719385848963631645178622285996034067138122948988356216244616367063577094909659282419323234123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4668242825476596367377481064312402119119615154513648221917614122967364858124337059514892243228751613227713987605787713283498775779133483747624603029835218188546876477800447 rfl
  have hInt17 : (72286823909552560854888790558493474744408112879166886673161343380276086972134456719385848963631645178622285996034067138122948988356216244616367063577094909659282419323234123 : Int) * 1099511627776 ≤ (1697950794525 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42141242867438232373811131600322265757578366103902178267693452440807348430462509075315870077031677834029965595418321302148307992827027636914973341498241581811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS002G024082F04AtanPositive.hi) = N3.frac (1697950794525) 1099511627776 := root129_rup_cert (1697950794525 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082F04AtanValue.lo = N3.frac (1697950794523) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G024082F04AtanValue.hi = N3.frac (1697950794525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697950794523 : Int) * 1099511627776 = (1697950794523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082F04AtanPositive.lo) = q11EdgeS002G024082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697950794525 : Int) * 1099511627776 = (1697950794525 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082F04AtanPositive.hi) = q11EdgeS002G024082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082F04 : EV := ⟨⟨((3679442006609 : Rat) / 549755813888), ((3679442006739 : Rat) / 549755813888)⟩, ⟨((1061262033919 : Rat) / 549755813888), ((4245048135751 : Rat) / 2199023255552)⟩, ⟨((1697950794523 : Rat) / 1099511627776), ((1697950794525 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G024082F04AtU_exact : edge q11EdgeS002G024082F04U q11EdgeS002G024082Y = q11EdgeS002G024082F04 := by
  refine q11Edge082_exact q11EdgeS002G024082F04U q11EdgeS002G024082Y q11EdgeS002G024082F04LogArgument q11EdgeS002G024082F04AtanArgument q11EdgeS002G024082F04LogValue q11EdgeS002G024082F04AtanValue q11EdgeS002G024082F04
    q11EdgeS002G024082F04LogArgument_exact q11EdgeS002G024082F04AtanArgument_exact q11EdgeS002G024082F04LogValue_exact q11EdgeS002G024082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F04U = N3.frac (346723183550028051701) (50322585762570245000) := rfl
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
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (346723183550028051701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346723183550028051701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082F04LogValue.lo = N3.frac (1061262033919) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G024082F04LogValue.hi = N3.frac (4245048135751) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1061262033919 : Int) * (549755813888 : Int) = (1061262033919 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.lo) = N3.frac (1061262033919) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4245048135751 : Int) * (2199023255552 : Int) = (4245048135751 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.hi) = N3.frac (4245048135751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082F04AtanValue.lo = N3.frac (1697950794523) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G024082F04AtanValue.hi = N3.frac (1697950794525) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1061262033919 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (511506220031 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.lo) - (1 : Rat)) = N3.frac (511506220031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (346723183550028051701 : Int) * (511506220031 : Int) * (27665134092850486166746562560000 : Int) = (177351065014789448309593949822731 : Int) * 50322585762570245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.lo) - (1 : Rat))) = N3.frac (177351065014789448309593949822731) (27665134092850486166746562560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (1697950794523 : Int) * (172907088080315538542166016 : Int) = (48799818257601728220609375 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082F04AtanValue.lo) = N3.frac (48799818257601728220609375) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((177351065014789448309593949822731 : Int) * 172907088080315538542166016 + (48799818257601728220609375 : Int) * 27665134092850486166746562560000) * (27665134092850486166746562560000 : Int) = (185159035936005724824891449822731 : Int) * 27665134092850486166746562560000 * 172907088080315538542166016 := rfl
  have hBridge57 : ((q11EdgeS002G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F04AtanValue.lo)) = N3.frac (185159035936005724824891449822731) (27665134092850486166746562560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4245048135751 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046024880199 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.hi) - (1 : Rat)) = N3.frac (2046024880199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (346723183550028051701 : Int) * (2046024880199 : Int) * (110660536371401944666986250240000 : Int) = (709404260085162032004627903168499 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.hi) - (1 : Rat))) = N3.frac (709404260085162032004627903168499) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (1697950794525 : Int) * (172907088080315538542166016 : Int) = (48799818257659209059765625 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082F04AtanValue.hi) = N3.frac (48799818257659209059765625) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((709404260085162032004627903168499 : Int) * 172907088080315538542166016 + (48799818257659209059765625 : Int) * 110660536371401944666986250240000) * (110660536371401944666986250240000 : Int) = (740636143770063925802877903168499 : Int) * 110660536371401944666986250240000 * 172907088080315538542166016 := rfl
  have hBridge77 : ((q11EdgeS002G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F04AtanValue.hi)) = N3.frac (740636143770063925802877903168499) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27665134092850486166746562560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7358884013218 : Int) * 27665134092850486166746562560000 ≤ (185159035936005724824891449822731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22834785880793127256484537696256 rfl
  have hInt80 : (185159035936005724824891449822731 : Int) * 1099511627776 < ((7358884013218 : Int)+1) * 27665134092850486166746562560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4830348212057358910262024863743 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F04AtanValue.lo))) = N3.frac (7358884013218) 1099511627776 := root129_rdn_cert (7358884013218 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110660536371401944666986250240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7358884013478 : Int)-1) * 110660536371401944666986250240000 < (740636143770063925802877903168499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62671662944717630072189012148223 rfl
  have hInt84 : (740636143770063925802877903168499 : Int) * 1099511627776 ≤ (7358884013478 : Int) * 110660536371401944666986250240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47988873426684314594797238091776 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F04AtanValue.hi))) = N3.frac (7358884013478) 1099511627776 := root129_rup_cert (7358884013478 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082F04.g.lo = N3.frac (3679442006609) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7358884013218 : Int) * 549755813888 = (3679442006609 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F04AtanValue.lo))) = q11EdgeS002G024082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082F04.g.hi = N3.frac (3679442006739) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7358884013478 : Int) * 549755813888 = (3679442006739 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F04AtanValue.hi))) = q11EdgeS002G024082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082F04.l.lo = N3.frac (1061262033919) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061262033919 : Int) * 549755813888 = (1061262033919 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.lo) = q11EdgeS002G024082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082F04.l.hi = N3.frac (4245048135751) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4245048135751 : Int) * 2199023255552 = (4245048135751 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F04LogValue.hi) = q11EdgeS002G024082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082F04.a.lo = N3.frac (1697950794523) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1697950794523 : Int) * 1099511627776 = (1697950794523 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G024082F04AtanValue.lo = q11EdgeS002G024082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082F04.a.hi = N3.frac (1697950794525) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1697950794525 : Int) * 1099511627776 = (1697950794525 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G024082F04AtanValue.hi = q11EdgeS002G024082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082F04_exact : edge (q11EdgeS002G024082X + frequencyEdge 4) q11EdgeS002G024082Y = q11EdgeS002G024082F04 := by
  rw [q11EdgeS002G024082F04U_exact]
  exact q11EdgeS002G024082F04AtU_exact

end Li2Lean.P0.Q11Data
end
