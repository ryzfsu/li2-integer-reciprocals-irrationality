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
def q11EdgeS002G024082P02U : Rat := ((95110254737176826701 : Rat) / 50322585762570245000)
def q11EdgeS002G024082P02LogArgument : Rat := ((9130544156045398094546857932956186543401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082P02AtanArgument : Rat := ((95110254737176826701 : Rat) / 9196934265000000000)
theorem q11EdgeS002G024082P02U_exact : q11EdgeS002G024082X - pinnedEdge 2 = q11EdgeS002G024082P02U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 32 - (16 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (95110254737176826701 : Int) * 50322585762570245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G024082X - pinnedEdge 2) = N3.frac (95110254737176826701) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082P02U = N3.frac (95110254737176826701) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (95110254737176826701 : Int) * 50322585762570245000 = (95110254737176826701 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X - pinnedEdge 2) = q11EdgeS002G024082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082P02LogArgument_exact : q11EdgeS002G024082P02U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082P02LogArgument := by
  have hBridge1 : q11EdgeS002G024082P02U = N3.frac (95110254737176826701) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95110254737176826701 : Int) * (95110254737176826701 : Int) * (2532362637831237526480028559360025000000 : Int) = (9045960556170667004321857932956186543401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082P02U * q11EdgeS002G024082P02U) = N3.frac (9045960556170667004321857932956186543401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02U ^ 2) = (q11EdgeS002G024082P02U * q11EdgeS002G024082P02U) := pow_two q11EdgeS002G024082P02U
  have hBridge8 : (q11EdgeS002G024082P02U ^ 2) = N3.frac (9045960556170667004321857932956186543401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9045960556170667004321857932956186543401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (9130544156045398094546857932956186543401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082P02U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (9130544156045398094546857932956186543401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082P02LogArgument = N3.frac (9130544156045398094546857932956186543401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9130544156045398094546857932956186543401 : Int) * 2532362637831237526480028559360025000000 = (9130544156045398094546857932956186543401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082P02U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082P02AtanArgument_exact : q11EdgeS002G024082P02U / q11EdgeS002G024082Y = q11EdgeS002G024082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G024082P02U = N3.frac (95110254737176826701) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95110254737176826701 : Int) * 10064517152514049 * (9196934265000000000 : Int) = (95110254737176826701 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082P02U / q11EdgeS002G024082Y) = N3.frac (95110254737176826701) (9196934265000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082P02AtanArgument = N3.frac (95110254737176826701) (9196934265000000000) := rfl
  have hInt10 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95110254737176826701 : Int) * 9196934265000000000 = (95110254737176826701 : Int) * 9196934265000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082P02U / q11EdgeS002G024082Y) = q11EdgeS002G024082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082P02LogK : Int := 2
def q11EdgeS002G024082P02LogDown : Rat := ((495542152885 : Rat) / 549755813888)
def q11EdgeS002G024082P02LogUp : Rat := ((991084305771 : Rat) / 1099511627776)
def q11EdgeS002G024082P02LogY : Rat := ((-54213661003 : Rat) / 1045297966773)
theorem q11EdgeS002G024082P02LogK_exact : logRed q11EdgeS002G024082P02LogArgument = q11EdgeS002G024082P02LogK := by
  have hBridge1 : q11EdgeS002G024082P02LogArgument = N3.frac (9130544156045398094546857932956186543401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (405824226113846081840644361479568016601 : Int) * 9130544156045398094546857932956186543401 + (-1463216981948048981202073429187874556143 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082P02LogArgument.num = (9130544156045398094546857932956186543401 : Int) ∧ q11EdgeS002G024082P02LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (405824226113846081840644361479568016601) (-1463216981948048981202073429187874556143) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9130544156045398094546857932956186543401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9130544156045398094546857932956186543401 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9130544156045398094546857932956186543401 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10129450551324950105920114237440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9130544156045398094546857932956186543401 : Int) * 1 * (10129450551324950105920114237440100000000 : Int) = (9130544156045398094546857932956186543401 : Int) * 2532362637831237526480028559360025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082P02LogArgument / pow2z (2 : Int)) = N3.frac (9130544156045398094546857932956186543401) (10129450551324950105920114237440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10129450551324950105920114237440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10129450551324950105920114237440099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (9130544156045398094546857932956186543401 : Int) * 3 ≤ (4 : Int) * 10129450551324950105920114237440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13126169737163606140039883150891840369797 rfl
  have hBridge42 : (q11EdgeS002G024082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10129450551324950105920114237440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10129450551324950105920114237440099999999 rfl
  have hInt45 : (2 : Int) * 10129450551324950105920114237440100000000 ≤ (9130544156045398094546857932956186543401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7132731365486294071800345323988359630203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G024082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9130544156045398094546857932956186543401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G024082P02LogDown_exact : rdn (q11EdgeS002G024082P02LogArgument / pow2z q11EdgeS002G024082P02LogK) = q11EdgeS002G024082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P02LogArgument = N3.frac (9130544156045398094546857932956186543401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10129450551324950105920114237440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9130544156045398094546857932956186543401 : Int) * 1 * (10129450551324950105920114237440100000000 : Int) = (9130544156045398094546857932956186543401 : Int) * 2532362637831237526480028559360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P02LogArgument / pow2z q11EdgeS002G024082P02LogK) = N3.frac (9130544156045398094546857932956186543401) (10129450551324950105920114237440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10129450551324950105920114237440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (991084305770 : Int) * 10129450551324950105920114237440100000000 ≤ (9130544156045398094546857932956186543401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2687880483420128878460891564963381106176 rfl
  have hInt18 : (9130544156045398094546857932956186543401 : Int) * 1099511627776 < ((991084305770 : Int)+1) * 10129450551324950105920114237440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7441570067904821227459222672476718893823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082P02LogArgument / pow2z q11EdgeS002G024082P02LogK)) = N3.frac (991084305770) 1099511627776 := root129_rdn_cert (991084305770 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P02LogDown = N3.frac (495542152885) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991084305770 : Int) * 549755813888 = (495542152885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082P02LogArgument / pow2z q11EdgeS002G024082P02LogK)) = q11EdgeS002G024082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P02LogUp_exact : rup (q11EdgeS002G024082P02LogArgument / pow2z q11EdgeS002G024082P02LogK) = q11EdgeS002G024082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P02LogArgument = N3.frac (9130544156045398094546857932956186543401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10129450551324950105920114237440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9130544156045398094546857932956186543401 : Int) * 1 * (10129450551324950105920114237440100000000 : Int) = (9130544156045398094546857932956186543401 : Int) * 2532362637831237526480028559360025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P02LogArgument / pow2z q11EdgeS002G024082P02LogK) = N3.frac (9130544156045398094546857932956186543401) (10129450551324950105920114237440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10129450551324950105920114237440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((991084305771 : Int)-1) * 10129450551324950105920114237440100000000 < (9130544156045398094546857932956186543401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2687880483420128878460891564963381106175 rfl
  have hInt18 : (9130544156045398094546857932956186543401 : Int) * 1099511627776 ≤ (991084305771 : Int) * 10129450551324950105920114237440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7441570067904821227459222672476718893824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082P02LogArgument / pow2z q11EdgeS002G024082P02LogK)) = N3.frac (991084305771) 1099511627776 := root129_rup_cert (991084305771 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P02LogUp = N3.frac (991084305771) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991084305771 : Int) * 1099511627776 = (991084305771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082P02LogArgument / pow2z q11EdgeS002G024082P02LogK)) = q11EdgeS002G024082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P02LogY_exact : logCoordinate q11EdgeS002G024082P02LogDown = q11EdgeS002G024082P02LogY := by
  have hBridge1 : q11EdgeS002G024082P02LogDown = N3.frac (495542152885) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((495542152885 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-54213661003 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082P02LogDown - (1 : Rat)) = N3.frac (-54213661003) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((495542152885 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1045297966773 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082P02LogDown + (1 : Rat)) = N3.frac (1045297966773) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54213661003 : Int) * 549755813888 * (1045297966773 : Int) = (-54213661003 : Int) * 549755813888 * (1045297966773 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082P02LogDown - (1 : Rat)) / (q11EdgeS002G024082P02LogDown + (1 : Rat))) = N3.frac (-54213661003) (1045297966773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082P02LogDown = ((q11EdgeS002G024082P02LogDown - (1 : Rat)) / (q11EdgeS002G024082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082P02LogDown = N3.frac (-54213661003) (1045297966773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt23 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54213661003 : Int) * 1045297966773 = (-54213661003 : Int) * 1045297966773 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082P02LogDown = q11EdgeS002G024082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082P02LogH0 : Rat := ((66682079515379943318973468662994020052330669057835149334421777465512664435507883060421713742663776526395193678665131601612 : Rat) / 66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985)
def q11EdgeS002G024082P02LogH1 : Rat := ((20357269210156069195399767712440646600386850497603186004718763088127032077370459938144910138320403 : Rat) / 60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465)
def q11EdgeS002G024082P02LogH2 : Rat := ((11182122154152507080649211390945703795815895852716503377205527576674533472 : Rat) / 55803167867743884758288698145133272031368400573627963540282045205216503585)
def q11EdgeS002G024082P02LogH3 : Rat := ((1462245366287845359035588874823389114068303085839 : Rat) / 10214300684740828336137652225321326559249217213973)
def q11EdgeS002G024082P02LogH4 : Rat := ((148710843482612095790900 : Rat) / 1335458470304160659152091)
def q11EdgeS002G024082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P02LogP1 : Rat := ((2939121039348202966009 : Rat) / 1092647839339767812033529)
def q11EdgeS002G024082P02LogP2 : Rat := ((8638432483939260847599752832239464809388081 : Rat) / 1193879300813863052275829480881713493938220193841)
def q11EdgeS002G024082P02LogP3 : Rat := ((25389398660534838967865550083772209772053713427307868632532738729 : Rat) / 1304489638466740163180774761834284281252767805617277069772827030771294889)
def q11EdgeS002G024082P02LogP4 : Rat := ((74622515779577028121713845837411091003666285234034590642776240928526053966233664862561 : Rat) / 1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281)
def q11EdgeS002G024082P02LogP5 : Rat := ((219324606136848111199125943097799874237767925327635321423662028257880665353235112155303438960768825539689049 : Rat) / 1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649)
def q11EdgeS002G024082P02LogP6 : Rat := ((644621564343568275148368813435725547978771075501731921002701551692180759804794503653547802614646376844558007077705108009376535441 : Rat) / 1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321)
theorem q11EdgeS002G024082P02LogH6_exact : hsum (q11EdgeS002G024082P02LogY ^ 2) 6 0 = q11EdgeS002G024082P02LogH6 := by
  have hBridge1 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt2 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge6 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge8 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082P02LogH5_exact : hsum (q11EdgeS002G024082P02LogY ^ 2) 5 1 = q11EdgeS002G024082P02LogH5 := by
  have hBridge1 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt2 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge6 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge8 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2939121039348202966009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1092647839339767812033529 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH6)) = q11EdgeS002G024082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 5 0 q11EdgeS002G024082P02LogH6 q11EdgeS002G024082P02LogH5 q11EdgeS002G024082P02LogH6_exact hBridge32
theorem q11EdgeS002G024082P02LogH4_exact : hsum (q11EdgeS002G024082P02LogY ^ 2) 4 2 = q11EdgeS002G024082P02LogH4 := by
  have hBridge1 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt2 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge6 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge8 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P02LogH4 = N3.frac (148710843482612095790900) (1335458470304160659152091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12019126232737445932368819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2939121039348202966009 : Int) * (1 : Int) * (12019126232737445932368819 : Int) = (2939121039348202966009 : Int) * 1092647839339767812033529 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH5) = N3.frac (2939121039348202966009) (12019126232737445932368819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12019126232737445932368819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1335458470304160659152091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12019126232737445932368819 + (2939121039348202966009 : Int) * 9) * (1335458470304160659152091 : Int) = (148710843482612095790900 : Int) * 9 * 12019126232737445932368819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH5)) = N3.frac (148710843482612095790900) (1335458470304160659152091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1335458470304160659152091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1335458470304160659152091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148710843482612095790900 : Int) * 1335458470304160659152091 = (148710843482612095790900 : Int) * 1335458470304160659152091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH5)) = q11EdgeS002G024082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 4 1 q11EdgeS002G024082P02LogH5 q11EdgeS002G024082P02LogH4 q11EdgeS002G024082P02LogH5_exact hBridge32
theorem q11EdgeS002G024082P02LogH3_exact : hsum (q11EdgeS002G024082P02LogY ^ 2) 3 3 = q11EdgeS002G024082P02LogH3 := by
  have hBridge1 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt2 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge6 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge8 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P02LogH3 = N3.frac (1462245366287845359035588874823389114068303085839) (10214300684740828336137652225321326559249217213973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P02LogH4 = N3.frac (148710843482612095790900) (1335458470304160659152091) := rfl
  have hInt19 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1335458470304160659152091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1459185812105832619448236032188760937035602459139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2939121039348202966009 : Int) * (148710843482612095790900 : Int) * (1459185812105832619448236032188760937035602459139 : Int) = (437079168858962798193263233518311004671518100 : Int) * 1092647839339767812033529 * 1335458470304160659152091 := rfl
  have hBridge23 : ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH4) = N3.frac (437079168858962798193263233518311004671518100) (1459185812105832619448236032188760937035602459139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1459185812105832619448236032188760937035602459139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10214300684740828336137652225321326559249217213973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1459185812105832619448236032188760937035602459139 + (437079168858962798193263233518311004671518100 : Int) * 7) * (10214300684740828336137652225321326559249217213973 : Int) = (1462245366287845359035588874823389114068303085839 : Int) * 7 * 1459185812105832619448236032188760937035602459139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH4)) = N3.frac (1462245366287845359035588874823389114068303085839) (10214300684740828336137652225321326559249217213973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10214300684740828336137652225321326559249217213973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10214300684740828336137652225321326559249217213973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1462245366287845359035588874823389114068303085839 : Int) * 10214300684740828336137652225321326559249217213973 = (1462245366287845359035588874823389114068303085839 : Int) * 10214300684740828336137652225321326559249217213973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH4)) = q11EdgeS002G024082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 3 2 q11EdgeS002G024082P02LogH4 q11EdgeS002G024082P02LogH3 q11EdgeS002G024082P02LogH4_exact hBridge32
theorem q11EdgeS002G024082P02LogH2_exact : hsum (q11EdgeS002G024082P02LogY ^ 2) 2 4 = q11EdgeS002G024082P02LogH2 := by
  have hBridge1 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt2 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge6 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge8 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P02LogH2 = N3.frac (11182122154152507080649211390945703795815895852716503377205527576674533472) (55803167867743884758288698145133272031368400573627963540282045205216503585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P02LogH3 = N3.frac (1462245366287845359035588874823389114068303085839) (10214300684740828336137652225321326559249217213973) := rfl
  have hInt19 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10214300684740828336137652225321326559249217213973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11160633573548776951657739629026654406273680114725592708056409041043300717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2939121039348202966009 : Int) * (1462245366287845359035588874823389114068303085839 : Int) * (11160633573548776951657739629026654406273680114725592708056409041043300717 : Int) = (4297716120746025798294352383809877908443147598182133829823707126246551 : Int) * 1092647839339767812033529 * 10214300684740828336137652225321326559249217213973 := rfl
  have hBridge23 : ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH3) = N3.frac (4297716120746025798294352383809877908443147598182133829823707126246551) (11160633573548776951657739629026654406273680114725592708056409041043300717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11160633573548776951657739629026654406273680114725592708056409041043300717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55803167867743884758288698145133272031368400573627963540282045205216503585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11160633573548776951657739629026654406273680114725592708056409041043300717 + (4297716120746025798294352383809877908443147598182133829823707126246551 : Int) * 5) * (55803167867743884758288698145133272031368400573627963540282045205216503585 : Int) = (11182122154152507080649211390945703795815895852716503377205527576674533472 : Int) * 5 * 11160633573548776951657739629026654406273680114725592708056409041043300717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH3)) = N3.frac (11182122154152507080649211390945703795815895852716503377205527576674533472) (55803167867743884758288698145133272031368400573627963540282045205216503585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55803167867743884758288698145133272031368400573627963540282045205216503585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55803167867743884758288698145133272031368400573627963540282045205216503585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11182122154152507080649211390945703795815895852716503377205527576674533472 : Int) * 55803167867743884758288698145133272031368400573627963540282045205216503585 = (11182122154152507080649211390945703795815895852716503377205527576674533472 : Int) * 55803167867743884758288698145133272031368400573627963540282045205216503585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH3)) = q11EdgeS002G024082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 2 3 q11EdgeS002G024082P02LogH3 q11EdgeS002G024082P02LogH2 q11EdgeS002G024082P02LogH3_exact hBridge32
theorem q11EdgeS002G024082P02LogH1_exact : hsum (q11EdgeS002G024082P02LogY ^ 2) 1 5 = q11EdgeS002G024082P02LogH1 := by
  have hBridge1 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt2 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge6 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge8 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P02LogH1 = N3.frac (20357269210156069195399767712440646600386850497603186004718763088127032077370459938144910138320403) (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P02LogH2 = N3.frac (11182122154152507080649211390945703795815895852716503377205527576674533472) (55803167867743884758288698145133272031368400573627963540282045205216503585) := rfl
  have hInt19 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55803167867743884758288698145133272031368400573627963540282045205216503585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2939121039348202966009 : Int) * (11182122154152507080649211390945703795815895852716503377205527576674533472 : Int) * (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 : Int) = (32865610487831282875683418259092401308558782180530985038484647823465237007252632127806748753248 : Int) * 1092647839339767812033529 * 55803167867743884758288698145133272031368400573627963540282045205216503585 := rfl
  have hBridge23 : ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH2) = N3.frac (32865610487831282875683418259092401308558782180530985038484647823465237007252632127806748753248) (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 + (32865610487831282875683418259092401308558782180530985038484647823465237007252632127806748753248 : Int) * 3) * (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 : Int) = (20357269210156069195399767712440646600386850497603186004718763088127032077370459938144910138320403 : Int) * 3 * 60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH2)) = N3.frac (20357269210156069195399767712440646600386850497603186004718763088127032077370459938144910138320403) (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20357269210156069195399767712440646600386850497603186004718763088127032077370459938144910138320403 : Int) * 60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 = (20357269210156069195399767712440646600386850497603186004718763088127032077370459938144910138320403 : Int) * 60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH2)) = q11EdgeS002G024082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 1 4 q11EdgeS002G024082P02LogH2 q11EdgeS002G024082P02LogH1 q11EdgeS002G024082P02LogH2_exact hBridge32
theorem q11EdgeS002G024082P02LogH0_exact : hsum (q11EdgeS002G024082P02LogY ^ 2) 0 6 = q11EdgeS002G024082P02LogH0 := by
  have hBridge1 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt2 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge6 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge8 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P02LogH0 = N3.frac (66682079515379943318973468662994020052330669057835149334421777465512664435507883060421713742663776526395193678665131601612) (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P02LogH1 = N3.frac (20357269210156069195399767712440646600386850497603186004718763088127032077370459938144910138320403) (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465) := rfl
  have hInt19 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2939121039348202966009 : Int) * (20357269210156069195399767712440646600386850497603186004718763088127032077370459938144910138320403 : Int) * (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 : Int) = (59832478239245076964559295338978043757902283991077626969966756782741963060407015423219022938244464967668655774160181627 : Int) * 1092647839339767812033529 * 60973210799004713737572252882544662597234875146267965059040835320910700521089621918051310168701465 := rfl
  have hBridge23 : ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH1) = N3.frac (59832478239245076964559295338978043757902283991077626969966756782741963060407015423219022938244464967668655774160181627) (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 + (59832478239245076964559295338978043757902283991077626969966756782741963060407015423219022938244464967668655774160181627 : Int) * 1) * (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 : Int) = (66682079515379943318973468662994020052330669057835149334421777465512664435507883060421713742663776526395193678665131601612 : Int) * 1 * 66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH1)) = N3.frac (66682079515379943318973468662994020052330669057835149334421777465512664435507883060421713742663776526395193678665131601612) (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66682079515379943318973468662994020052330669057835149334421777465512664435507883060421713742663776526395193678665131601612 : Int) * 66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 = (66682079515379943318973468662994020052330669057835149334421777465512664435507883060421713742663776526395193678665131601612 : Int) * 66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P02LogY ^ 2) * q11EdgeS002G024082P02LogH1)) = q11EdgeS002G024082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 0 5 q11EdgeS002G024082P02LogH1 q11EdgeS002G024082P02LogH0 q11EdgeS002G024082P02LogH1_exact hBridge32
theorem q11EdgeS002G024082P02LogP0_exact : (q11EdgeS002G024082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P02LogP0 := by
  have hBridge1 : q11EdgeS002G024082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082P02LogP1_exact : (q11EdgeS002G024082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P02LogP1 := by
  have hBridge1 : q11EdgeS002G024082P02LogP1 = N3.frac (2939121039348202966009) (1092647839339767812033529) := rfl
  have hBridge2 : q11EdgeS002G024082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt4 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge8 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge10 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2939121039348202966009 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1 * 1092647839339767812033529 := rfl
  have hBridge15 : (q11EdgeS002G024082P02LogP0 * (q11EdgeS002G024082P02LogY ^ 2)) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2939121039348202966009 : Int) * 1092647839339767812033529 = (2939121039348202966009 : Int) * 1092647839339767812033529 := rfl
  have hBridge19 : (q11EdgeS002G024082P02LogP0 * (q11EdgeS002G024082P02LogY ^ 2)) = q11EdgeS002G024082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 0 q11EdgeS002G024082P02LogP0 q11EdgeS002G024082P02LogP1 q11EdgeS002G024082P02LogP0_exact hBridge19
theorem q11EdgeS002G024082P02LogP2_exact : (q11EdgeS002G024082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P02LogP2 := by
  have hBridge1 : q11EdgeS002G024082P02LogP2 = N3.frac (8638432483939260847599752832239464809388081) (1193879300813863052275829480881713493938220193841) := rfl
  have hBridge2 : q11EdgeS002G024082P02LogP1 = N3.frac (2939121039348202966009) (1092647839339767812033529) := rfl
  have hBridge3 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt4 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge8 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge10 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge9.trans hBridge8
  have hInt11 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1193879300813863052275829480881713493938220193841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2939121039348202966009 : Int) * (2939121039348202966009 : Int) * (1193879300813863052275829480881713493938220193841 : Int) = (8638432483939260847599752832239464809388081 : Int) * 1092647839339767812033529 * 1092647839339767812033529 := rfl
  have hBridge15 : (q11EdgeS002G024082P02LogP1 * (q11EdgeS002G024082P02LogY ^ 2)) = N3.frac (8638432483939260847599752832239464809388081) (1193879300813863052275829480881713493938220193841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1193879300813863052275829480881713493938220193841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193879300813863052275829480881713493938220193841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8638432483939260847599752832239464809388081 : Int) * 1193879300813863052275829480881713493938220193841 = (8638432483939260847599752832239464809388081 : Int) * 1193879300813863052275829480881713493938220193841 := rfl
  have hBridge19 : (q11EdgeS002G024082P02LogP1 * (q11EdgeS002G024082P02LogY ^ 2)) = q11EdgeS002G024082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 1 q11EdgeS002G024082P02LogP1 q11EdgeS002G024082P02LogP2 q11EdgeS002G024082P02LogP1_exact hBridge19
theorem q11EdgeS002G024082P02LogP3_exact : (q11EdgeS002G024082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P02LogP3 := by
  have hBridge1 : q11EdgeS002G024082P02LogP3 = N3.frac (25389398660534838967865550083772209772053713427307868632532738729) (1304489638466740163180774761834284281252767805617277069772827030771294889) := rfl
  have hBridge2 : q11EdgeS002G024082P02LogP2 = N3.frac (8638432483939260847599752832239464809388081) (1193879300813863052275829480881713493938220193841) := rfl
  have hBridge3 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt4 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge8 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge10 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge9.trans hBridge8
  have hInt11 : (1193879300813863052275829480881713493938220193841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1304489638466740163180774761834284281252767805617277069772827030771294889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8638432483939260847599752832239464809388081 : Int) * (2939121039348202966009 : Int) * (1304489638466740163180774761834284281252767805617277069772827030771294889 : Int) = (25389398660534838967865550083772209772053713427307868632532738729 : Int) * 1193879300813863052275829480881713493938220193841 * 1092647839339767812033529 := rfl
  have hBridge15 : (q11EdgeS002G024082P02LogP2 * (q11EdgeS002G024082P02LogY ^ 2)) = N3.frac (25389398660534838967865550083772209772053713427307868632532738729) (1304489638466740163180774761834284281252767805617277069772827030771294889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1304489638466740163180774761834284281252767805617277069772827030771294889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1304489638466740163180774761834284281252767805617277069772827030771294889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25389398660534838967865550083772209772053713427307868632532738729 : Int) * 1304489638466740163180774761834284281252767805617277069772827030771294889 = (25389398660534838967865550083772209772053713427307868632532738729 : Int) * 1304489638466740163180774761834284281252767805617277069772827030771294889 := rfl
  have hBridge19 : (q11EdgeS002G024082P02LogP2 * (q11EdgeS002G024082P02LogY ^ 2)) = q11EdgeS002G024082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 2 q11EdgeS002G024082P02LogP2 q11EdgeS002G024082P02LogP3 q11EdgeS002G024082P02LogP2_exact hBridge19
theorem q11EdgeS002G024082P02LogP4_exact : (q11EdgeS002G024082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P02LogP4 := by
  have hBridge1 : q11EdgeS002G024082P02LogP4 = N3.frac (74622515779577028121713845837411091003666285234034590642776240928526053966233664862561) (1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281) := rfl
  have hBridge2 : q11EdgeS002G024082P02LogP3 = N3.frac (25389398660534838967865550083772209772053713427307868632532738729) (1304489638466740163180774761834284281252767805617277069772827030771294889) := rfl
  have hBridge3 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt4 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge8 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge10 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge9.trans hBridge8
  have hInt11 : (1304489638466740163180774761834284281252767805617277069772827030771294889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25389398660534838967865550083772209772053713427307868632532738729 : Int) * (2939121039348202966009 : Int) * (1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281 : Int) = (74622515779577028121713845837411091003666285234034590642776240928526053966233664862561 : Int) * 1304489638466740163180774761834284281252767805617277069772827030771294889 * 1092647839339767812033529 := rfl
  have hBridge15 : (q11EdgeS002G024082P02LogP3 * (q11EdgeS002G024082P02LogY ^ 2)) = N3.frac (74622515779577028121713845837411091003666285234034590642776240928526053966233664862561) (1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74622515779577028121713845837411091003666285234034590642776240928526053966233664862561 : Int) * 1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281 = (74622515779577028121713845837411091003666285234034590642776240928526053966233664862561 : Int) * 1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281 := rfl
  have hBridge19 : (q11EdgeS002G024082P02LogP3 * (q11EdgeS002G024082P02LogY ^ 2)) = q11EdgeS002G024082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 3 q11EdgeS002G024082P02LogP3 q11EdgeS002G024082P02LogP4 q11EdgeS002G024082P02LogP3_exact hBridge19
theorem q11EdgeS002G024082P02LogP5_exact : (q11EdgeS002G024082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P02LogP5 := by
  have hBridge1 : q11EdgeS002G024082P02LogP5 = N3.frac (219324606136848111199125943097799874237767925327635321423662028257880665353235112155303438960768825539689049) (1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649) := rfl
  have hBridge2 : q11EdgeS002G024082P02LogP4 = N3.frac (74622515779577028121713845837411091003666285234034590642776240928526053966233664862561) (1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281) := rfl
  have hBridge3 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt4 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge8 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge10 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge9.trans hBridge8
  have hInt11 : (1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74622515779577028121713845837411091003666285234034590642776240928526053966233664862561 : Int) * (2939121039348202966009 : Int) * (1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649 : Int) = (219324606136848111199125943097799874237767925327635321423662028257880665353235112155303438960768825539689049 : Int) * 1425347784911798502956234482968576528247049029393277105276279267242068323869627525357043614333281 * 1092647839339767812033529 := rfl
  have hBridge15 : (q11EdgeS002G024082P02LogP4 * (q11EdgeS002G024082P02LogY ^ 2)) = N3.frac (219324606136848111199125943097799874237767925327635321423662028257880665353235112155303438960768825539689049) (1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219324606136848111199125943097799874237767925327635321423662028257880665353235112155303438960768825539689049 : Int) * 1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649 = (219324606136848111199125943097799874237767925327635321423662028257880665353235112155303438960768825539689049 : Int) * 1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649 := rfl
  have hBridge19 : (q11EdgeS002G024082P02LogP4 * (q11EdgeS002G024082P02LogY ^ 2)) = q11EdgeS002G024082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 4 q11EdgeS002G024082P02LogP4 q11EdgeS002G024082P02LogP5 q11EdgeS002G024082P02LogP4_exact hBridge19
theorem q11EdgeS002G024082P02LogP6_exact : (q11EdgeS002G024082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P02LogP6 := by
  have hBridge1 : q11EdgeS002G024082P02LogP6 = N3.frac (644621564343568275148368813435725547978771075501731921002701551692180759804794503653547802614646376844558007077705108009376535441) (1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321) := rfl
  have hBridge2 : q11EdgeS002G024082P02LogP5 = N3.frac (219324606136848111199125943097799874237767925327635321423662028257880665353235112155303438960768825539689049) (1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649) := rfl
  have hBridge3 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hInt4 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge8 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge10 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge9.trans hBridge8
  have hInt11 : (1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (219324606136848111199125943097799874237767925327635321423662028257880665353235112155303438960768825539689049 : Int) * (2939121039348202966009 : Int) * (1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321 : Int) = (644621564343568275148368813435725547978771075501731921002701551692180759804794503653547802614646376844558007077705108009376535441 : Int) * 1557403177491600738124883595607520462538064677830121156797574795788491694161109829623341435006570879358046039496152578649 * 1092647839339767812033529 := rfl
  have hBridge15 : (q11EdgeS002G024082P02LogP5 * (q11EdgeS002G024082P02LogY ^ 2)) = N3.frac (644621564343568275148368813435725547978771075501731921002701551692180759804794503653547802614646376844558007077705108009376535441) (1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (644621564343568275148368813435725547978771075501731921002701551692180759804794503653547802614646376844558007077705108009376535441 : Int) * 1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321 = (644621564343568275148368813435725547978771075501731921002701551692180759804794503653547802614646376844558007077705108009376535441 : Int) * 1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321 := rfl
  have hBridge19 : (q11EdgeS002G024082P02LogP5 * (q11EdgeS002G024082P02LogY ^ 2)) = q11EdgeS002G024082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02LogY ^ 2) 5 q11EdgeS002G024082P02LogP5 q11EdgeS002G024082P02LogP6 q11EdgeS002G024082P02LogP5_exact hBridge19
def q11EdgeS002G024082P02LogPositive : QI := ⟨((1410093511587 : Rat) / 1099511627776), ((1410093511589 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082P02LogPositive_exact : logPos q11EdgeS002G024082P02LogArgument q11EdgeS002G024082P02LogK = q11EdgeS002G024082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082P02LogArgument q11EdgeS002G024082P02LogK q11EdgeS002G024082P02LogDown q11EdgeS002G024082P02LogUp q11EdgeS002G024082P02LogY q11EdgeS002G024082P02LogH0 q11EdgeS002G024082P02LogP6 q11EdgeS002G024082P02LogPositive
    q11EdgeS002G024082P02LogDown_exact q11EdgeS002G024082P02LogUp_exact q11EdgeS002G024082P02LogY_exact q11EdgeS002G024082P02LogH0_exact q11EdgeS002G024082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P02LogDown = N3.frac (495542152885) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G024082P02LogUp = N3.frac (991084305771) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082P02LogY = N3.frac (-54213661003) (1045297966773) := rfl
  have hBridge7 : q11EdgeS002G024082P02LogH0 = N3.frac (66682079515379943318973468662994020052330669057835149334421777465512664435507883060421713742663776526395193678665131601612) (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985) := rfl
  have hBridge8 : q11EdgeS002G024082P02LogP6 = N3.frac (644621564343568275148368813435725547978771075501731921002701551692180759804794503653547802614646376844558007077705108009376535441) (1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (495542152885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495542152884 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1045297966773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045297966772 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54213661003 : Int) * 1 < (0 : Int) * 1045297966773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54213661002 rfl
  have hBridge16 : q11EdgeS002G024082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G024082P02LogY) = N3.frac (54213661003) (1045297966773) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54213661003) (1045297966773))
  have hInt18 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54213661003 : Int) * (66682079515379943318973468662994020052330669057835149334421777465512664435507883060421713742663776526395193678665131601612 : Int) * (69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405 : Int) = (-3615079653821898771840182328046601454133239212361656187074223322536008113309918728371868955065080358809737911703679958206175416336836 : Int) * 1045297966773 * 66622247037140698242008909367655042008572766773844071707451810708729922472447476044998494719725532061427525022890971419985 := rfl
  have hBridge22 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0) = N3.frac (-3615079653821898771840182328046601454133239212361656187074223322536008113309918728371868955065080358809737911703679958206175416336836) (69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3615079653821898771840182328046601454133239212361656187074223322536008113309918728371868955065080358809737911703679958206175416336836 : Int) * (69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405 : Int) = (-7230159307643797543680364656093202908266478424723312374148446645072016226619837456743737910130160717619475823407359916412350832673672 : Int) * 1 * 69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0)) = N3.frac (-7230159307643797543680364656093202908266478424723312374148446645072016226619837456743737910130160717619475823407359916412350832673672) (69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1778776459662571222730420366666612756466808059638537488180624330281286492198120623400032549140360891304868650436502544983186568638249499510674777682383840133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54213661003 : Int) * (644621564343568275148368813435725547978771075501731921002701551692180759804794503653547802614646376844558007077705108009376535441 : Int) * (1778776459662571222730420366666612756466808059638537488180624330281286492198120623400032549140360891304868650436502544983186568638249499510674777682383840133 : Int) = (34947294964545762692279096380021776587467506927792612504624437770621968717856097675151085529205995716973056621079979404821839637780989107323 : Int) * 1045297966773 * 1701693216867086457233345975175499688723346085852223846972314204782148798232254096212888003235431977109462520594714346323976659234995145797522321 := rfl
  have hBridge32 : ((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) = N3.frac (34947294964545762692279096380021776587467506927792612504624437770621968717856097675151085529205995716973056621079979404821839637780989107323) (1778776459662571222730420366666612756466808059638537488180624330281286492198120623400032549140360891304868650436502544983186568638249499510674777682383840133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1045297966773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54213661003 : Int) * (-54213661003 : Int) * (1092647839339767812033529 : Int) = (2939121039348202966009 : Int) * 1045297966773 * 1045297966773 := rfl
  have hBridge37 : (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) = N3.frac (2939121039348202966009) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G024082P02LogY ^ 2) = (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogY) := pow_two q11EdgeS002G024082P02LogY
  have hBridge39 : (q11EdgeS002G024082P02LogY ^ 2) = N3.frac (2939121039348202966009) (1092647839339767812033529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1092647839339767812033529 - (2939121039348202966009 : Int) * 1) * (1092647839339767812033529 : Int) = (1089708718300419609067520 : Int) * 1 * 1092647839339767812033529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2)) = N3.frac (1089708718300419609067520) (1092647839339767812033529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1778776459662571222730420366666612756466808059638537488180624330281286492198120623400032549140360891304868650436502544983186568638249499510674777682383840133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1092647839339767812033529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1773991716464753145653511902387927910192251429689927771129825745884623826017724966255543058999211368038614139023632316314380236979977310923053168457720791040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1089708718300419609067520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34947294964545762692279096380021776587467506927792612504624437770621968717856097675151085529205995716973056621079979404821839637780989107323 : Int) * 1092647839339767812033529 * (1773991716464753145653511902387927910192251429689927771129825745884623826017724966255543058999211368038614139023632316314380236979977310923053168457720791040 : Int) = (34947294964545762692279096380021776587467506927792612504624437770621968717856097675151085529205995716973056621079979404821839637780989107323 : Int) * 1778776459662571222730420366666612756466808059638537488180624330281286492198120623400032549140360891304868650436502544983186568638249499510674777682383840133 * (1089708718300419609067520 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2))) = N3.frac (34947294964545762692279096380021776587467506927792612504624437770621968717856097675151085529205995716973056621079979404821839637780989107323) (1773991716464753145653511902387927910192251429689927771129825745884623826017724966255543058999211368038614139023632316314380236979977310923053168457720791040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1773991716464753145653511902387927910192251429689927771129825745884623826017724966255543058999211368038614139023632316314380236979977310923053168457720791040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (886995858232376572826755951193963955096125714844963885564912872942311913008862483127771529499605684019307069511816158157190118489988655461526584228860395520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (34947294964545762692279096380021776587467506927792612504624437770621968717856097675151085529205995716973056621079979404821839637780989107323 : Int) * (886995858232376572826755951193963955096125714844963885564912872942311913008862483127771529499605684019307069511816158157190118489988655461526584228860395520 : Int) = (34947294964545762692279096380021776587467506927792612504624437770621968717856097675151085529205995716973056621079979404821839637780989107323 : Int) * 1 * 1773991716464753145653511902387927910192251429689927771129825745884623826017724966255543058999211368038614139023632316314380236979977310923053168457720791040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2)))) = N3.frac (34947294964545762692279096380021776587467506927792612504624437770621968717856097675151085529205995716973056621079979404821839637780989107323) (886995858232376572826755951193963955096125714844963885564912872942311913008862483127771529499605684019307069511816158157190118489988655461526584228860395520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G024082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G024082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G024082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G024082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((991084305771 : Int) * 549755813888 - (495542152885 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G024082P02LogUp - q11EdgeS002G024082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (991084305770 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (495542152885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (991084305770 : Int) = (1 : Int) * 1099511627776 * (495542152885 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G024082P02LogUp - q11EdgeS002G024082P02LogDown) / q11EdgeS002G024082P02LogDown) = N3.frac (1) (991084305770) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (886995858232376572826755951193963955096125714844963885564912872942311913008862483127771529499605684019307069511816158157190118489988655461526584228860395520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7230159307643797543680364656093202908266478424723312374148446645072016226619837456743737910130160717619475823407359916412350832673672 : Int) * 886995858232376572826755951193963955096125714844963885564912872942311913008862483127771529499605684019307069511816158157190118489988655461526584228860395520 - (34947294964545762692279096380021776587467506927792612504624437770621968717856097675151085529205995716973056621079979404821839637780989107323 : Int) * 69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405) * (68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040 : Int) = (-7090890869016337360148060177290931135202477423753349682625809015672178384583458839618775004655755593606762344110927626951814019140170291337828314686898163967 : Int) * 69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405 * 886995858232376572826755951193963955096125714844963885564912872942311913008862483127771529499605684019307069511816158157190118489988655461526584228860395520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2))))) = N3.frac (-7090890869016337360148060177290931135202477423753349682625809015672178384583458839618775004655755593606762344110927626951814019140170291337828314686898163967) (68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G024082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7090890869016337360148060177290931135202477423753349682625809015672178384583458839618775004655755593606762344110927626951814019140170291337828314686898163967 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040) * (6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000 : Int) = (8353346404028917523573892267777951243316716983509189972257553613934749627989195921206429606375975566642044467571625468115847393929563182197142045650174378845523732858131761 : Int) * 68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2))))) + ((q11EdgeS002G024082P02LogK : Rat) * L2.lo)) = N3.frac (8353346404028917523573892267777951243316716983509189972257553613934749627989195921206429606375975566642044467571625468115847393929563182197142045650174378845523732858131761) (6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (886995858232376572826755951193963955096125714844963885564912872942311913008862483127771529499605684019307069511816158157190118489988655461526584228860395520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13659736216778599221532041648387044908480336008612443837699658243311603460336482240167681554293927533897328870481968835620727824745825294107509397124450091008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7230159307643797543680364656093202908266478424723312374148446645072016226619837456743737910130160717619475823407359916412350832673672 : Int) * 886995858232376572826755951193963955096125714844963885564912872942311913008862483127771529499605684019307069511816158157190118489988655461526584228860395520 + (34947294964545762692279096380021776587467506927792612504624437770621968717856097675151085529205995716973056621079979404821839637780989107323 : Int) * 69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405) * (13659736216778599221532041648387044908480336008612443837699658243311603460336482240167681554293927533897328870481968835620727824745825294107509397124450091008 : Int) = (-1418178173803266395652927127448695304844326980079951042525948427121970534484008432767118490963342724067918169277517442620218874564668389754904819282915127245 : Int) * 69640099369771695287901448456961048542403015144318338873138992206712656081635267822872549986374675160425815246325512707769173158158405 * 886995858232376572826755951193963955096125714844963885564912872942311913008862483127771529499605684019307069511816158157190118489988655461526584228860395520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2))))) = N3.frac (-1418178173803266395652927127448695304844326980079951042525948427121970534484008432767118490963342724067918169277517442620218874564668389754904819282915127245) (13659736216778599221532041648387044908480336008612443837699658243311603460336482240167681554293927533897328870481968835620727824745825294107509397124450091008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13659736216778599221532041648387044908480336008612443837699658243311603460336482240167681554293927533897328870481968835620727824745825294107509397124450091008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (991084305770 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1418178173803266395652927127448695304844326980079951042525948427121970534484008432767118490963342724067918169277517442620218874564668389754904819282915127245 : Int) * 991084305770 + (1 : Int) * 13659736216778599221532041648387044908480336008612443837699658243311603460336482240167681554293927533897328870481968835620727824745825294107509397124450091008) * (68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040 : Int) = (-7090890868947418889149749575669534092724851635034778450423796282910752584624533234149595121479242938567854775251590493248193090231272597491803777296170364673 : Int) * 13659736216778599221532041648387044908480336008612443837699658243311603460336482240167681554293927533897328870481968835620727824745825294107509397124450091008 * 991084305770 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2))))) + ((q11EdgeS002G024082P02LogUp - q11EdgeS002G024082P02LogDown) / q11EdgeS002G024082P02LogDown)) = N3.frac (-7090890868947418889149749575669534092724851635034778450423796282910752584624533234149595121479242938567854775251590493248193090231272597491803777296170364673) (68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G024082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7090890868947418889149749575669534092724851635034778450423796282910752584624533234149595121479242938567854775251590493248193090231272597491803777296170364673 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040) * (6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000 : Int) = (8353346404035490101158626990276767069226612518520714333037012240953444528343192406716520998681338027488047464436161411055853098581750279956601714347358565040427592375347919 : Int) * 68298681083892996107660208241935224542401680043062219188498291216558017301682411200838407771469637669486644352409844178103639123729126470537546985622250455040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2))))) + ((q11EdgeS002G024082P02LogUp - q11EdgeS002G024082P02LogDown) / q11EdgeS002G024082P02LogDown)) + ((q11EdgeS002G024082P02LogK : Rat) * L2.hi)) = N3.frac (8353346404035490101158626990276767069226612518520714333037012240953444528343192406716520998681338027488047464436161411055853098581750279956601714347358565040427592375347919) (6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1410093511587 : Int) * 6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000 ≤ (8353346404028917523573892267777951243316716983509189972257553613934749627989195921206429606375975566642044467571625468115847393929563182197142045650174378845523732858131761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463135657958573559703327155836320296236237624574562589437401880410359352109554679325657686837680249701452002747504934443006918104852143287481806958251166084229415395393536 rfl
  have hInt115 : (8353346404028917523573892267777951243316716983509189972257553613934749627989195921206429606375975566642044467571625468115847393929563182197142045650174378845523732858131761 : Int) * 1099511627776 < ((1410093511587 : Int)+1) * 6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6050334141454439527346176956591889441770514393692326905315319068434361231012928688674220983994919167936052989967362102195600023473929601720752883290452833915770584604606463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2))))) + ((q11EdgeS002G024082P02LogK : Rat) * L2.lo))) = N3.frac (1410093511587) 1099511627776 := root129_rdn_cert (1410093511587 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1410093511589 : Int)-1) * 6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000 < (8353346404035490101158626990276767069226612518520714333037012240953444528343192406716520998681338027488047464436161411055853098581750279956601714347358565040427592375347919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176291337421285776474462022027186564865034446008120232055964802898433179170855739521059594478901977964085798857365330656531752534813229741904907554157339683396794024198143 rfl
  have hInt119 : (8353346404035490101158626990276767069226612518520714333037012240953444528343192406716520998681338027488047464436161411055853098581750279956601714347358565040427592375347919 : Int) * 1099511627776 ≤ (1410093511589 : Int) * 6513469799413013087049504112428209738006752018266889494752720948844720583122483367999878670832599417637504992714867036638606941578781745008234690248704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5337178461991727310575042090401023173141717572258769262696756145946287403951627628478819076353697439673419193857501705982075189043968515266329782694546660316603205975801856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2))))) + ((q11EdgeS002G024082P02LogUp - q11EdgeS002G024082P02LogDown) / q11EdgeS002G024082P02LogDown)) + ((q11EdgeS002G024082P02LogK : Rat) * L2.hi))) = N3.frac (1410093511589) 1099511627776 := root129_rup_cert (1410093511589 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G024082P02LogPositive.lo = N3.frac (1410093511587) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G024082P02LogPositive.hi = N3.frac (1410093511589) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1410093511587 : Int) * 1099511627776 = (1410093511587 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2))))) + ((q11EdgeS002G024082P02LogK : Rat) * L2.lo))) = q11EdgeS002G024082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1410093511589 : Int) * 1099511627776 = (1410093511589 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G024082P02LogY * q11EdgeS002G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P02LogY) * q11EdgeS002G024082P02LogP6) / ((1 : Rat) - (q11EdgeS002G024082P02LogY ^ 2))))) + ((q11EdgeS002G024082P02LogUp - q11EdgeS002G024082P02LogDown) / q11EdgeS002G024082P02LogDown)) + ((q11EdgeS002G024082P02LogK : Rat) * L2.hi))) = q11EdgeS002G024082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G024082P02LogValue : QI := ⟨((1410093511587 : Rat) / 1099511627776), ((1410093511589 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082P02LogValue_exact : logI q11EdgeS002G024082P02LogArgument = q11EdgeS002G024082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082P02LogArgument q11EdgeS002G024082P02LogK q11EdgeS002G024082P02LogPositive q11EdgeS002G024082P02LogValue q11EdgeS002G024082P02LogK_exact q11EdgeS002G024082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P02LogArgument = N3.frac (9130544156045398094546857932956186543401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (9130544156045398094546857932956186543401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9130544156045398094546857932956186543400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P02LogPositive.lo = N3.frac (1410093511587) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G024082P02LogPositive.hi = N3.frac (1410093511589) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G024082P02LogValue.lo = N3.frac (1410093511587) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G024082P02LogValue.hi = N3.frac (1410093511589) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1410093511587 : Int) * 1099511627776 = (1410093511587 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G024082P02LogPositive.lo = q11EdgeS002G024082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1410093511589 : Int) * 1099511627776 = (1410093511589 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G024082P02LogPositive.hi = q11EdgeS002G024082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082P02AtanMagnitude : Rat := ((95110254737176826701 : Rat) / 9196934265000000000)
def q11EdgeS002G024082P02AtanReduced : Rat := ((9196934265000000000 : Rat) / 95110254737176826701)
def q11EdgeS002G024082P02AtanRatio : Rat := ((9196934265000000000 : Rat) / 95110254737176826701)
def q11EdgeS002G024082P02AtanDown : Rat := ((53160072971 : Rat) / 549755813888)
def q11EdgeS002G024082P02AtanUp : Rat := ((106320145943 : Rat) / 1099511627776)
def q11EdgeS002G024082P02AtanIndex : Nat := 0
theorem q11EdgeS002G024082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082P02AtanArgument = q11EdgeS002G024082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082P02AtanArgument = N3.frac (95110254737176826701) (9196934265000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (0 : Int) * 9196934265000000000 ≤ (95110254737176826701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95110254737176826701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082P02AtanMagnitude = N3.frac (95110254737176826701) (9196934265000000000) := rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95110254737176826701 : Int) * 9196934265000000000 = (95110254737176826701 : Int) * 9196934265000000000 := rfl
  have hBridge11 : q11EdgeS002G024082P02AtanArgument = q11EdgeS002G024082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082P02AtanMagnitude = q11EdgeS002G024082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G024082P02AtanMagnitude = N3.frac (95110254737176826701) (9196934265000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (1 : Int) * 9196934265000000000 < (95110254737176826701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85913320472176826700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9196934265000000000 * (95110254737176826701 : Int) = (9196934265000000000 : Int) * 1 * (95110254737176826701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082P02AtanMagnitude) = N3.frac (9196934265000000000) (95110254737176826701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082P02AtanReduced = N3.frac (9196934265000000000) (95110254737176826701) := rfl
  have hInt14 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9196934265000000000 : Int) * 95110254737176826701 = (9196934265000000000 : Int) * 95110254737176826701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082P02AtanMagnitude) = q11EdgeS002G024082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082P02AtanIndex_exact : atIdx q11EdgeS002G024082P02AtanReduced = q11EdgeS002G024082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G024082P02AtanReduced = N3.frac (9196934265000000000) (95110254737176826701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (95110254737176826701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95110254737176826700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9196934265000000000 : Int) * 8 < (1 : Int) * 95110254737176826701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21534780617176826700 rfl
  have hBridge13 : q11EdgeS002G024082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082P02AtanIndex]
theorem q11EdgeS002G024082P02AtanRatio_exact : (q11EdgeS002G024082P02AtanReduced - (q11EdgeS002G024082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082P02AtanReduced * ((q11EdgeS002G024082P02AtanIndex : Rat) / 4)) = q11EdgeS002G024082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G024082P02AtanReduced = N3.frac (9196934265000000000) (95110254737176826701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9196934265000000000 : Int) * 1 - (0 : Int) * 95110254737176826701) * (95110254737176826701 : Int) = (9196934265000000000 : Int) * 95110254737176826701 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082P02AtanReduced - ((q11EdgeS002G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (9196934265000000000) (95110254737176826701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9196934265000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 95110254737176826701 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082P02AtanReduced * ((q11EdgeS002G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082P02AtanReduced * ((q11EdgeS002G024082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9196934265000000000 : Int) * 1 * (95110254737176826701 : Int) = (9196934265000000000 : Int) * 95110254737176826701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P02AtanReduced - ((q11EdgeS002G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P02AtanReduced * ((q11EdgeS002G024082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9196934265000000000) (95110254737176826701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082P02AtanRatio = N3.frac (9196934265000000000) (95110254737176826701) := rfl
  have hInt35 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (95110254737176826701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9196934265000000000 : Int) * 95110254737176826701 = (9196934265000000000 : Int) * 95110254737176826701 := rfl
  have hBridge38 : ((q11EdgeS002G024082P02AtanReduced - ((q11EdgeS002G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P02AtanReduced * ((q11EdgeS002G024082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082P02AtanDown_exact : rdn q11EdgeS002G024082P02AtanRatio = q11EdgeS002G024082P02AtanDown := by
  have hBridge1 : q11EdgeS002G024082P02AtanRatio = N3.frac (9196934265000000000) (95110254737176826701) := rfl
  have hInt2 : 0 < (95110254737176826701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (106320145942 : Int) * 95110254737176826701 ≤ (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21583076729237602658 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 < ((106320145942 : Int)+1) * 95110254737176826701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73527178007939224042 rfl
  have hBridge5 : (rdn q11EdgeS002G024082P02AtanRatio) = N3.frac (106320145942) 1099511627776 := root129_rdn_cert (106320145942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106320145942 : Int) * 549755813888 = (53160072971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082P02AtanRatio) = q11EdgeS002G024082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082P02AtanUp_exact : rup q11EdgeS002G024082P02AtanRatio = q11EdgeS002G024082P02AtanUp := by
  have hBridge1 : q11EdgeS002G024082P02AtanRatio = N3.frac (9196934265000000000) (95110254737176826701) := rfl
  have hInt2 : 0 < (95110254737176826701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((106320145943 : Int)-1) * 95110254737176826701 < (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21583076729237602657 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 ≤ (106320145943 : Int) * 95110254737176826701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73527178007939224043 rfl
  have hBridge5 : (rup q11EdgeS002G024082P02AtanRatio) = N3.frac (106320145943) 1099511627776 := root129_rup_cert (106320145943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P02AtanUp = N3.frac (106320145943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106320145943 : Int) * 1099511627776 = (106320145943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082P02AtanRatio) = q11EdgeS002G024082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082P02AtanH0 : Rat := ((8710706649845721150822960944993642566550752835745221154139206198512271137000979703733753993748051084544050895582742613757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G024082P02AtanH1 : Rat := ((9583265363080039286891220897169878117618010255332078975197599782070230114746395305743258295150683 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G024082P02AtanH2 : Rat := ((19004785161244546957203756590129122095540414731117990339301332384418347917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G024082P02AtanH3 : Rat := ((8977778499522940800000720084102774675402826956559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G024082P02AtanH4 : Rat := ((3299112063715691827540415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G024082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P02AtanP1 : Rat := ((2825993358282044766841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G024082P02AtanP2 : Rat := ((7986238461054229439582198534658394053119281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G024082P02AtanP3 : Rat := ((22569056848595870838752022155325833675223685896031126578406561321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G024082P02AtanP4 : Rat := ((63780004756821826993222600248970815488211006551774652878900927779850942611086013956961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G024082P02AtanP5 : Rat := ((180241869833975704843027862417563779279960554022395757075634805611899771632974891495544910413325137053930201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G024082P02AtanP6 : Rat := ((509362327035152180772074720853483490746574950879553854066049260289474975147376486572464152517830110056616957041505071183733265041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G024082P02AtanH6_exact : hsum (-q11EdgeS002G024082P02AtanDown ^ 2) 6 0 = q11EdgeS002G024082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge8 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (-2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082P02AtanH5_exact : hsum (-q11EdgeS002G024082P02AtanDown ^ 2) 5 1 = q11EdgeS002G024082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge8 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (-2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2825993358282044766841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH6)) = q11EdgeS002G024082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P02AtanDown ^ 2) 5 0 q11EdgeS002G024082P02AtanH6 q11EdgeS002G024082P02AtanH5 q11EdgeS002G024082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_28e06950ceccefd5 : q11EdgeS002G024082P02AtanH4 = N3.frac (3299112063715691827540415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanH4_exact : hsum (-q11EdgeS002G024082P02AtanDown ^ 2) 4 2 = q11EdgeS002G024082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge8 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (-2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P02AtanH4 = N3.frac (3299112063715691827540415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_28e06950ceccefd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2825993358282044766841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2825993358282044766841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH5) = N3.frac (-2825993358282044766841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2825993358282044766841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3299112063715691827540415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH5)) = N3.frac (3299112063715691827540415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3299112063715691827540415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3299112063715691827540415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH5)) = q11EdgeS002G024082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P02AtanDown ^ 2) 4 1 q11EdgeS002G024082P02AtanH5 q11EdgeS002G024082P02AtanH4 q11EdgeS002G024082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_34d73c47d4fb4380 : q11EdgeS002G024082P02AtanH3 = N3.frac (8977778499522940800000720084102774675402826956559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanH3_exact : hsum (-q11EdgeS002G024082P02AtanDown ^ 2) 3 3 = q11EdgeS002G024082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge8 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (-2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P02AtanH3 = N3.frac (8977778499522940800000720084102774675402826956559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_34d73c47d4fb4380
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P02AtanH4 = N3.frac (3299112063715691827540415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_28e06950ceccefd5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2825993358282044766841 : Int) * (3299112063715691827540415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9323268780288715197797116904175215531179379015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH4) = N3.frac (-9323268780288715197797116904175215531179379015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9323268780288715197797116904175215531179379015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8977778499522940800000720084102774675402826956559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH4)) = N3.frac (8977778499522940800000720084102774675402826956559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8977778499522940800000720084102774675402826956559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8977778499522940800000720084102774675402826956559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH4)) = q11EdgeS002G024082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P02AtanDown ^ 2) 3 2 q11EdgeS002G024082P02AtanH4 q11EdgeS002G024082P02AtanH3 q11EdgeS002G024082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4792bad5a94b2af8 : q11EdgeS002G024082P02AtanH2 = N3.frac (19004785161244546957203756590129122095540414731117990339301332384418347917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanH2_exact : hsum (-q11EdgeS002G024082P02AtanDown ^ 2) 2 4 = q11EdgeS002G024082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge8 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (-2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P02AtanH2 = N3.frac (19004785161244546957203756590129122095540414731117990339301332384418347917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4792bad5a94b2af8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P02AtanH3 = N3.frac (8977778499522940800000720084102774675402826956559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_34d73c47d4fb4380
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2825993358282044766841 : Int) * (8977778499522940800000720084102774675402826956559 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-25371142411779172313077332020558491730811867947664238321836952790660119 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH3) = N3.frac (-25371142411779172313077332020558491730811867947664238321836952790660119) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-25371142411779172313077332020558491730811867947664238321836952790660119 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19004785161244546957203756590129122095540414731117990339301332384418347917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH3)) = N3.frac (19004785161244546957203756590129122095540414731117990339301332384418347917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19004785161244546957203756590129122095540414731117990339301332384418347917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19004785161244546957203756590129122095540414731117990339301332384418347917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH3)) = q11EdgeS002G024082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P02AtanDown ^ 2) 2 3 q11EdgeS002G024082P02AtanH3 q11EdgeS002G024082P02AtanH2 q11EdgeS002G024082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cf053e025c02c8ce : q11EdgeS002G024082P02AtanH1 = N3.frac (9583265363080039286891220897169878117618010255332078975197599782070230114746395305743258295150683) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanH1_exact : hsum (-q11EdgeS002G024082P02AtanDown ^ 2) 1 5 = q11EdgeS002G024082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge8 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (-2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P02AtanH1 = N3.frac (9583265363080039286891220897169878117618010255332078975197599782070230114746395305743258295150683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cf053e025c02c8ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P02AtanH2 = N3.frac (19004785161244546957203756590129122095540414731117990339301332384418347917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4792bad5a94b2af8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2825993358282044766841 : Int) * (19004785161244546957203756590129122095540414731117990339301332384418347917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-53707396641254248914443441212280836937160538894225514211904346971425288677979050805652683020197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH2) = N3.frac (-53707396641254248914443441212280836937160538894225514211904346971425288677979050805652683020197) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-53707396641254248914443441212280836937160538894225514211904346971425288677979050805652683020197 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9583265363080039286891220897169878117618010255332078975197599782070230114746395305743258295150683 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH2)) = N3.frac (9583265363080039286891220897169878117618010255332078975197599782070230114746395305743258295150683) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9583265363080039286891220897169878117618010255332078975197599782070230114746395305743258295150683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9583265363080039286891220897169878117618010255332078975197599782070230114746395305743258295150683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH2)) = q11EdgeS002G024082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P02AtanDown ^ 2) 1 4 q11EdgeS002G024082P02AtanH2 q11EdgeS002G024082P02AtanH1 q11EdgeS002G024082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc6eafae44ccde7c : q11EdgeS002G024082P02AtanH0 = N3.frac (8710706649845721150822960944993642566550752835745221154139206198512271137000979703733753993748051084544050895582742613757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanH0_exact : hsum (-q11EdgeS002G024082P02AtanDown ^ 2) 0 6 = q11EdgeS002G024082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge8 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (-2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P02AtanH0 = N3.frac (8710706649845721150822960944993642566550752835745221154139206198512271137000979703733753993748051084544050895582742613757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cc6eafae44ccde7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P02AtanH1 = N3.frac (9583265363080039286891220897169878117618010255332078975197599782070230114746395305743258295150683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cf053e025c02c8ce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2825993358282044766841 : Int) * (9583265363080039286891220897169878117618010255332078975197599782070230114746395305743258295150683 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-27082244266718559292038987614205230863730144873196298945007346813260123046241721453473690935227807961226927547696902403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH1) = N3.frac (-27082244266718559292038987614205230863730144873196298945007346813260123046241721453473690935227807961226927547696902403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-27082244266718559292038987614205230863730144873196298945007346813260123046241721453473690935227807961226927547696902403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8710706649845721150822960944993642566550752835745221154139206198512271137000979703733753993748051084544050895582742613757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH1)) = N3.frac (8710706649845721150822960944993642566550752835745221154139206198512271137000979703733753993748051084544050895582742613757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8710706649845721150822960944993642566550752835745221154139206198512271137000979703733753993748051084544050895582742613757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8710706649845721150822960944993642566550752835745221154139206198512271137000979703733753993748051084544050895582742613757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P02AtanDown ^ 2)) * q11EdgeS002G024082P02AtanH1)) = q11EdgeS002G024082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P02AtanDown ^ 2) 0 5 q11EdgeS002G024082P02AtanH1 q11EdgeS002G024082P02AtanH0 q11EdgeS002G024082P02AtanH1_exact hBridge33
theorem q11EdgeS002G024082P02AtanP0_exact : (q11EdgeS002G024082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G024082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_313bbfcab98230f3 : q11EdgeS002G024082P02AtanP1 = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanP1_exact : (q11EdgeS002G024082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G024082P02AtanP1 = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_313bbfcab98230f3
  have hBridge2 : q11EdgeS002G024082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge10 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2825993358282044766841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P02AtanP0 * (q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2825993358282044766841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2825993358282044766841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P02AtanP0 * (q11EdgeS002G024082P02AtanDown ^ 2)) = q11EdgeS002G024082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02AtanDown ^ 2) 0 q11EdgeS002G024082P02AtanP0 q11EdgeS002G024082P02AtanP1 q11EdgeS002G024082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7ca6c430e977ec89 : q11EdgeS002G024082P02AtanP2 = N3.frac (7986238461054229439582198534658394053119281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanP2_exact : (q11EdgeS002G024082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G024082P02AtanP2 = N3.frac (7986238461054229439582198534658394053119281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ca6c430e977ec89
  have hBridge2 : q11EdgeS002G024082P02AtanP1 = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_313bbfcab98230f3
  have hBridge3 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge10 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2825993358282044766841 : Int) * (2825993358282044766841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7986238461054229439582198534658394053119281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P02AtanP1 * (q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (7986238461054229439582198534658394053119281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7986238461054229439582198534658394053119281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7986238461054229439582198534658394053119281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P02AtanP1 * (q11EdgeS002G024082P02AtanDown ^ 2)) = q11EdgeS002G024082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02AtanDown ^ 2) 1 q11EdgeS002G024082P02AtanP1 q11EdgeS002G024082P02AtanP2 q11EdgeS002G024082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_793ce70e42510552 : q11EdgeS002G024082P02AtanP3 = N3.frac (22569056848595870838752022155325833675223685896031126578406561321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanP3_exact : (q11EdgeS002G024082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G024082P02AtanP3 = N3.frac (22569056848595870838752022155325833675223685896031126578406561321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_793ce70e42510552
  have hBridge2 : q11EdgeS002G024082P02AtanP2 = N3.frac (7986238461054229439582198534658394053119281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ca6c430e977ec89
  have hBridge3 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge10 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7986238461054229439582198534658394053119281 : Int) * (2825993358282044766841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (22569056848595870838752022155325833675223685896031126578406561321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P02AtanP2 * (q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (22569056848595870838752022155325833675223685896031126578406561321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22569056848595870838752022155325833675223685896031126578406561321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (22569056848595870838752022155325833675223685896031126578406561321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P02AtanP2 * (q11EdgeS002G024082P02AtanDown ^ 2)) = q11EdgeS002G024082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02AtanDown ^ 2) 2 q11EdgeS002G024082P02AtanP2 q11EdgeS002G024082P02AtanP3 q11EdgeS002G024082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_81f80fbc506da215 : q11EdgeS002G024082P02AtanP4 = N3.frac (63780004756821826993222600248970815488211006551774652878900927779850942611086013956961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanP4_exact : (q11EdgeS002G024082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G024082P02AtanP4 = N3.frac (63780004756821826993222600248970815488211006551774652878900927779850942611086013956961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_81f80fbc506da215
  have hBridge2 : q11EdgeS002G024082P02AtanP3 = N3.frac (22569056848595870838752022155325833675223685896031126578406561321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_793ce70e42510552
  have hBridge3 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge10 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22569056848595870838752022155325833675223685896031126578406561321 : Int) * (2825993358282044766841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (63780004756821826993222600248970815488211006551774652878900927779850942611086013956961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P02AtanP3 * (q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (63780004756821826993222600248970815488211006551774652878900927779850942611086013956961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63780004756821826993222600248970815488211006551774652878900927779850942611086013956961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (63780004756821826993222600248970815488211006551774652878900927779850942611086013956961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P02AtanP3 * (q11EdgeS002G024082P02AtanDown ^ 2)) = q11EdgeS002G024082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02AtanDown ^ 2) 3 q11EdgeS002G024082P02AtanP3 q11EdgeS002G024082P02AtanP4 q11EdgeS002G024082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_14500c12cf7740f2 : q11EdgeS002G024082P02AtanP5 = N3.frac (180241869833975704843027862417563779279960554022395757075634805611899771632974891495544910413325137053930201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanP5_exact : (q11EdgeS002G024082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G024082P02AtanP5 = N3.frac (180241869833975704843027862417563779279960554022395757075634805611899771632974891495544910413325137053930201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_14500c12cf7740f2
  have hBridge2 : q11EdgeS002G024082P02AtanP4 = N3.frac (63780004756821826993222600248970815488211006551774652878900927779850942611086013956961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_81f80fbc506da215
  have hBridge3 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge10 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63780004756821826993222600248970815488211006551774652878900927779850942611086013956961 : Int) * (2825993358282044766841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (180241869833975704843027862417563779279960554022395757075634805611899771632974891495544910413325137053930201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P02AtanP4 * (q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (180241869833975704843027862417563779279960554022395757075634805611899771632974891495544910413325137053930201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180241869833975704843027862417563779279960554022395757075634805611899771632974891495544910413325137053930201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (180241869833975704843027862417563779279960554022395757075634805611899771632974891495544910413325137053930201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P02AtanP4 * (q11EdgeS002G024082P02AtanDown ^ 2)) = q11EdgeS002G024082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02AtanDown ^ 2) 4 q11EdgeS002G024082P02AtanP4 q11EdgeS002G024082P02AtanP5 q11EdgeS002G024082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_43cbc7f8a6f09ce0 : q11EdgeS002G024082P02AtanP6 = N3.frac (509362327035152180772074720853483490746574950879553854066049260289474975147376486572464152517830110056616957041505071183733265041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanP6_exact : (q11EdgeS002G024082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G024082P02AtanP6 = N3.frac (509362327035152180772074720853483490746574950879553854066049260289474975147376486572464152517830110056616957041505071183733265041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_43cbc7f8a6f09ce0
  have hBridge2 : q11EdgeS002G024082P02AtanP5 = N3.frac (180241869833975704843027862417563779279960554022395757075634805611899771632974891495544910413325137053930201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_14500c12cf7740f2
  have hBridge3 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53160072971 : Int) * (53160072971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2825993358282044766841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P02AtanDown ^ 2) = (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanDown) := pow_two q11EdgeS002G024082P02AtanDown
  have hBridge10 : (q11EdgeS002G024082P02AtanDown ^ 2) = N3.frac (2825993358282044766841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180241869833975704843027862417563779279960554022395757075634805611899771632974891495544910413325137053930201 : Int) * (2825993358282044766841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (509362327035152180772074720853483490746574950879553854066049260289474975147376486572464152517830110056616957041505071183733265041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P02AtanP5 * (q11EdgeS002G024082P02AtanDown ^ 2)) = N3.frac (509362327035152180772074720853483490746574950879553854066049260289474975147376486572464152517830110056616957041505071183733265041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (509362327035152180772074720853483490746574950879553854066049260289474975147376486572464152517830110056616957041505071183733265041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (509362327035152180772074720853483490746574950879553854066049260289474975147376486572464152517830110056616957041505071183733265041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P02AtanP5 * (q11EdgeS002G024082P02AtanDown ^ 2)) = q11EdgeS002G024082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P02AtanDown ^ 2) 5 q11EdgeS002G024082P02AtanP5 q11EdgeS002G024082P02AtanP6 q11EdgeS002G024082P02AtanP5_exact hBridge19
def q11EdgeS002G024082P02AtanSeries : QI := ⟨((1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269 : Rat) / (45045 * 2 ^ 507)), ((1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G024082P02AtanShifted : QI := ⟨((1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269 : Rat) / (45045 * 2 ^ 507)), ((1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G024082P02AtanPositive : QI := ⟨((530761403429749657534492035107892009033517933707099034517718329092167067810333152354610650043504233842912115448713918659033043774269798798052859037437767300503934807913721 : Rat) / (859165191650390625 * 2 ^ 507)), ((530761403430080641155091741007723361678268529618810080524409407058950994487338538004261853680511575734363883703419185566410794697515974147399199515352241841390924352899847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G024082P02AtanValue : QI := ⟨((1621118213049 : Rat) / 1099511627776), ((1621118213051 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6207e2f9fa6674bd : q11EdgeS002G024082P02AtanSeries.lo = N3.frac (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6cddc7a6531646c6 : q11EdgeS002G024082P02AtanSeries.hi = N3.frac (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanSeries_exact : atser q11EdgeS002G024082P02AtanRatio = q11EdgeS002G024082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082P02AtanRatio q11EdgeS002G024082P02AtanDown q11EdgeS002G024082P02AtanUp q11EdgeS002G024082P02AtanH0 q11EdgeS002G024082P02AtanP6 q11EdgeS002G024082P02AtanSeries
    q11EdgeS002G024082P02AtanDown_exact q11EdgeS002G024082P02AtanUp_exact q11EdgeS002G024082P02AtanH0_exact q11EdgeS002G024082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P02AtanDown = N3.frac (53160072971) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G024082P02AtanUp = N3.frac (106320145943) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082P02AtanH0 = N3.frac (8710706649845721150822960944993642566550752835745221154139206198512271137000979703733753993748051084544050895582742613757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cc6eafae44ccde7c
  have hBridge7 : q11EdgeS002G024082P02AtanP6 = N3.frac (509362327035152180772074720853483490746574950879553854066049260289474975147376486572464152517830110056616957041505071183733265041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_43cbc7f8a6f09ce0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (53160072971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53160072971 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (53160072971 : Int) * (8710706649845721150822960944993642566550752835745221154139206198512271137000979703733753993748051084544050895582742613757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (463061801134773482269866700538145155968929744523201133718573040204927845281909219148976323463409073443397435873116498915633388462047 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanH0) = N3.frac (463061801134773482269866700538145155968929744523201133718573040204927845281909219148976323463409073443397435873116498915633388462047) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53160072971 : Int) * (509362327035152180772074720853483490746574950879553854066049260289474975147376486572464152517830110056616957041505071183733265041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (27077738473867056011933275279635637767631727657077823514075463730669062262112945505401796027129522029190718377722381859793809717779643306811 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanP6) = N3.frac (27077738473867056011933275279635637767631727657077823514075463730669062262112945505401796027129522029190718377722381859793809717779643306811) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27077738473867056011933275279635637767631727657077823514075463730669062262112945505401796027129522029190718377722381859793809717779643306811 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (27077738473867056011933275279635637767631727657077823514075463730669062262112945505401796027129522029190718377722381859793809717779643306811 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanP6) / (13 : Rat)) = N3.frac (27077738473867056011933275279635637767631727657077823514075463730669062262112945505401796027129522029190718377722381859793809717779643306811) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((463061801134773482269866700538145155968929744523201133718573040204927845281909219148976323463409073443397435873116498915633388462047 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (27077738473867056011933275279635637767631727657077823514075463730669062262112945505401796027129522029190718377722381859793809717779643306811 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanH0) - ((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanP6) / (13 : Rat))) = N3.frac (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((463061801134773482269866700538145155968929744523201133718573040204927845281909219148976323463409073443397435873116498915633388462047 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (27077738473867056011933275279635637767631727657077823514075463730669062262112945505401796027129522029190718377722381859793809717779643306811 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1819373944274611800195317794577062432451993034255829222610292136862538906745352820815218003513194024295415975792735482064884220896996551618384411955753732499 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanH0) + ((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanP6) / (13 : Rat))) = N3.frac (1819373944274611800195317794577062432451993034255829222610292136862538906745352820815218003513194024295415975792735482064884220896996551618384411955753732499) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((106320145943 : Int) * 549755813888 - (53160072971 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G024082P02AtanUp - q11EdgeS002G024082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1819373944274611800195317794577062432451993034255829222610292136862538906745352820815218003513194024295415975792735482064884220896996551618384411955753732499 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanH0) + ((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P02AtanUp - q11EdgeS002G024082P02AtanDown)) = N3.frac (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082P02AtanSeries.lo = N3.frac (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6207e2f9fa6674bd
  have hBridge52 : q11EdgeS002G024082P02AtanSeries.hi = N3.frac (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cddc7a6531646c6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanH0) - ((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanP6) / (13 : Rat))) = q11EdgeS002G024082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanH0) + ((q11EdgeS002G024082P02AtanDown * q11EdgeS002G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P02AtanUp - q11EdgeS002G024082P02AtanDown)) = q11EdgeS002G024082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1072e5b30da77001 : q11EdgeS002G024082P02AtanShifted.lo = N3.frac (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c40d9bfe124be510 : q11EdgeS002G024082P02AtanShifted.hi = N3.frac (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanShifted_exact : atanS q11EdgeS002G024082P02AtanReduced = q11EdgeS002G024082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082P02AtanReduced q11EdgeS002G024082P02AtanRatio q11EdgeS002G024082P02AtanIndex q11EdgeS002G024082P02AtanSeries q11EdgeS002G024082P02AtanShifted
    q11EdgeS002G024082P02AtanIndex_exact q11EdgeS002G024082P02AtanRatio_exact q11EdgeS002G024082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P02AtanSeries.lo = N3.frac (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6207e2f9fa6674bd
  have hBridge5 : q11EdgeS002G024082P02AtanSeries.hi = N3.frac (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cddc7a6531646c6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082P02AtanSeries.lo) = N3.frac (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082P02AtanSeries.hi) = N3.frac (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082P02AtanShifted.lo = N3.frac (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1072e5b30da77001
  have hBridge17 : q11EdgeS002G024082P02AtanShifted.hi = N3.frac (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c40d9bfe124be510
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082P02AtanSeries.lo) = q11EdgeS002G024082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082P02AtanSeries.hi) = q11EdgeS002G024082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c876698e1dc6f451 : q11EdgeS002G024082P02AtanPositive.lo = N3.frac (530761403429749657534492035107892009033517933707099034517718329092167067810333152354610650043504233842912115448713918659033043774269798798052859037437767300503934807913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd98fd50607d7181 : q11EdgeS002G024082P02AtanPositive.hi = N3.frac (530761403430080641155091741007723361678268529618810080524409407058950994487338538004261853680511575734363883703419185566410794697515974147399199515352241841390924352899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P02AtanPositive_exact : atanP q11EdgeS002G024082P02AtanMagnitude = q11EdgeS002G024082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082P02AtanMagnitude q11EdgeS002G024082P02AtanReduced q11EdgeS002G024082P02AtanShifted q11EdgeS002G024082P02AtanPositive
    q11EdgeS002G024082P02AtanReduced_exact q11EdgeS002G024082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P02AtanMagnitude = N3.frac (95110254737176826701) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (1 : Int) * 9196934265000000000 < (95110254737176826701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85913320472176826700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082P02AtanShifted.lo = N3.frac (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1072e5b30da77001
  have hBridge24 : q11EdgeS002G024082P02AtanShifted.hi = N3.frac (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c40d9bfe124be510
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1819373944291777225421023833403061461653168959090112133173810645833541192542023337169604764054981034599675618839719662254381750356020654897739092230609914259 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530761403429749657534492035107892009033517933707099034517718329092167067810333152354610650043504233842912115448713918659033043774269798798052859037437767300503934807913721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P02AtanShifted.hi) = N3.frac (530761403429749657534492035107892009033517933707099034517718329092167067810333152354610650043504233842912115448713918659033043774269798798052859037437767300503934807913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1819373944274424151467693895878899734854305159286099534737628587545586363781699284213741560800841589848947968205073190386526604790708180517040199027637532269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530761403430080641155091741007723361678268529618810080524409407058950994487338538004261853680511575734363883703419185566410794697515974147399199515352241841390924352899847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P02AtanShifted.lo) = N3.frac (530761403430080641155091741007723361678268529618810080524409407058950994487338538004261853680511575734363883703419185566410794697515974147399199515352241841390924352899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082P02AtanPositive.lo = N3.frac (530761403429749657534492035107892009033517933707099034517718329092167067810333152354610650043504233842912115448713918659033043774269798798052859037437767300503934807913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c876698e1dc6f451
  have hBridge46 : q11EdgeS002G024082P02AtanPositive.hi = N3.frac (530761403430080641155091741007723361678268529618810080524409407058950994487338538004261853680511575734363883703419185566410794697515974147399199515352241841390924352899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd98fd50607d7181
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (530761403429749657534492035107892009033517933707099034517718329092167067810333152354610650043504233842912115448713918659033043774269798798052859037437767300503934807913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530761403429749657534492035107892009033517933707099034517718329092167067810333152354610650043504233842912115448713918659033043774269798798052859037437767300503934807913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P02AtanShifted.hi) = q11EdgeS002G024082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (530761403430080641155091741007723361678268529618810080524409407058950994487338538004261853680511575734363883703419185566410794697515974147399199515352241841390924352899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530761403430080641155091741007723361678268529618810080524409407058950994487338538004261853680511575734363883703419185566410794697515974147399199515352241841390924352899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P02AtanShifted.lo) = q11EdgeS002G024082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082P02AtanValue_exact : atanI q11EdgeS002G024082P02AtanArgument = q11EdgeS002G024082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082P02AtanArgument q11EdgeS002G024082P02AtanMagnitude q11EdgeS002G024082P02AtanPositive q11EdgeS002G024082P02AtanValue
    q11EdgeS002G024082P02AtanMagnitude_exact q11EdgeS002G024082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P02AtanArgument = N3.frac (95110254737176826701) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (0 : Int) * 9196934265000000000 ≤ (95110254737176826701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95110254737176826701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P02AtanPositive.lo = N3.frac (530761403429749657534492035107892009033517933707099034517718329092167067810333152354610650043504233842912115448713918659033043774269798798052859037437767300503934807913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c876698e1dc6f451
  have hBridge10 : q11EdgeS002G024082P02AtanPositive.hi = N3.frac (530761403430080641155091741007723361678268529618810080524409407058950994487338538004261853680511575734363883703419185566410794697515974147399199515352241841390924352899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd98fd50607d7181
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1621118213049 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (530761403429749657534492035107892009033517933707099034517718329092167067810333152354610650043504233842912115448713918659033043774269798798052859037437767300503934807913721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 311588216585394836116621049386271856508387727810482365834365523812407395091262711253328378979763745027703854120496944336995062618987076720670602788301905742201263275114496 rfl
  have hInt13 : (530761403429749657534492035107892009033517933707099034517718329092167067810333152354610650043504233842912115448713918659033043774269798798052859037437767300503934807913721 : Int) * 1099511627776 < ((1621118213049 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48396841844003871243594111486773074672273016730557315421188332818184272045086325183968743356223444324985820407154284663518099786065187757081310115173294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G024082P02AtanPositive.lo) = N3.frac (1621118213049) 1099511627776 := root129_rdn_cert (1621118213049 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1621118213051 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (530761403430080641155091741007723361678268529618810080524409407058950994487338538004261853680511575734363883703419185566410794697515974147399199515352241841390924352899847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 315523497608772767986847238822837297759149959445974407413535347489037892721539832379625172976864969199524768044302056680770996540055088703380370047190847210190240871350271 rfl
  have hInt17 : (530761403430080641155091741007723361678268529618810080524409407058950994487338538004261853680511575734363883703419185566410794697515974147399199515352241841390924352899847 : Int) * 1099511627776 ≤ (1621118213051 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44461560820625939373367922050207633421510785095065273842018509141553774414809204057671949359122220153164906483349172319742165864997175774371542856284352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G024082P02AtanPositive.hi) = N3.frac (1621118213051) 1099511627776 := root129_rup_cert (1621118213051 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082P02AtanValue.lo = N3.frac (1621118213049) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G024082P02AtanValue.hi = N3.frac (1621118213051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1621118213049 : Int) * 1099511627776 = (1621118213049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082P02AtanPositive.lo) = q11EdgeS002G024082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1621118213051 : Int) * 1099511627776 = (1621118213051 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082P02AtanPositive.hi) = q11EdgeS002G024082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082P02 : EV := ⟨⟨((-14039630811 : Rat) / 34359738368), ((-112317046487 : Rat) / 274877906944)⟩, ⟨((1410093511587 : Rat) / 2199023255552), ((1410093511589 : Rat) / 2199023255552)⟩, ⟨((1621118213049 : Rat) / 1099511627776), ((1621118213051 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G024082P02AtU_exact : edge q11EdgeS002G024082P02U q11EdgeS002G024082Y = q11EdgeS002G024082P02 := by
  refine q11Edge082_exact q11EdgeS002G024082P02U q11EdgeS002G024082Y q11EdgeS002G024082P02LogArgument q11EdgeS002G024082P02AtanArgument q11EdgeS002G024082P02LogValue q11EdgeS002G024082P02AtanValue q11EdgeS002G024082P02
    q11EdgeS002G024082P02LogArgument_exact q11EdgeS002G024082P02AtanArgument_exact q11EdgeS002G024082P02LogValue_exact q11EdgeS002G024082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P02U = N3.frac (95110254737176826701) (50322585762570245000) := rfl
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
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (95110254737176826701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95110254737176826701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082P02LogValue.lo = N3.frac (1410093511587) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G024082P02LogValue.hi = N3.frac (1410093511589) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1410093511587 : Int) * (2199023255552 : Int) = (1410093511587 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.lo) = N3.frac (1410093511587) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1410093511589 : Int) * (2199023255552 : Int) = (1410093511589 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.hi) = N3.frac (1410093511589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082P02AtanValue.lo = N3.frac (1621118213049) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G024082P02AtanValue.hi = N3.frac (1621118213051) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1410093511587 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-788929743965 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.lo) - (1 : Rat)) = N3.frac (-788929743965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22132107274280388933397250048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (95110254737176826701 : Int) * (-788929743965 : Int) * (22132107274280388933397250048000 : Int) = (-15007061783649368451230221121893 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.lo) - (1 : Rat))) = N3.frac (-15007061783649368451230221121893) (22132107274280388933397250048000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (1621118213049 : Int) * (172907088080315538542166016 : Int) = (46591617628768494449953125 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082P02AtanValue.lo) = N3.frac (46591617628768494449953125) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22132107274280388933397250048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22132107274280388933397250048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15007061783649368451230221121893 : Int) * 172907088080315538542166016 + (46591617628768494449953125 : Int) * 22132107274280388933397250048000) * (22132107274280388933397250048000 : Int) = (-9043334727167001161636221121893 : Int) * 22132107274280388933397250048000 * 172907088080315538542166016 := rfl
  have hBridge57 : ((q11EdgeS002G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P02AtanValue.lo)) = N3.frac (-9043334727167001161636221121893) (22132107274280388933397250048000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1410093511589 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-788929743963 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.hi) - (1 : Rat)) = N3.frac (-788929743963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (95110254737176826701 : Int) * (-788929743963 : Int) * (110660536371401944666986250240000 : Int) = (-75035308918056621746676751956063 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.hi) - (1 : Rat))) = N3.frac (-75035308918056621746676751956063) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (1621118213051 : Int) * (172907088080315538542166016 : Int) = (46591617628825975289109375 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082P02AtanValue.hi) = N3.frac (46591617628825975289109375) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75035308918056621746676751956063 : Int) * 172907088080315538542166016 + (46591617628825975289109375 : Int) * 110660536371401944666986250240000) * (110660536371401944666986250240000 : Int) = (-45216673635607997561646751956063 : Int) * 110660536371401944666986250240000 * 172907088080315538542166016 := rfl
  have hBridge77 : ((q11EdgeS002G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P02AtanValue.hi)) = N3.frac (-45216673635607997561646751956063) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22132107274280388933397250048000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-449268185952 : Int) * 22132107274280388933397250048000 ≤ (-9043334727167001161636221121893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20395346093274308356259585196032 rfl
  have hInt80 : (-9043334727167001161636221121893 : Int) * 1099511627776 < ((-449268185952 : Int)+1) * 22132107274280388933397250048000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1736761181006080577137664851967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P02AtanValue.lo))) = N3.frac (-449268185952) 1099511627776 := root129_rdn_cert (-449268185952 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110660536371401944666986250240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-449268185948 : Int)-1) * 110660536371401944666986250240000 < (-45216673635607997561646751956063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19593328017728403936424715354111 rfl
  have hInt84 : (-45216673635607997561646751956063 : Int) * 1099511627776 ≤ (-449268185948 : Int) * 110660536371401944666986250240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91067208353673540730561534885888 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P02AtanValue.hi))) = N3.frac (-449268185948) 1099511627776 := root129_rup_cert (-449268185948 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082P02.g.lo = N3.frac (-14039630811) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-449268185952 : Int) * 34359738368 = (-14039630811 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P02AtanValue.lo))) = q11EdgeS002G024082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082P02.g.hi = N3.frac (-112317046487) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-449268185948 : Int) * 274877906944 = (-112317046487 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P02AtanValue.hi))) = q11EdgeS002G024082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082P02.l.lo = N3.frac (1410093511587) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1410093511587 : Int) * 2199023255552 = (1410093511587 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.lo) = q11EdgeS002G024082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082P02.l.hi = N3.frac (1410093511589) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1410093511589 : Int) * 2199023255552 = (1410093511589 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P02LogValue.hi) = q11EdgeS002G024082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082P02.a.lo = N3.frac (1621118213049) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1621118213049 : Int) * 1099511627776 = (1621118213049 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G024082P02AtanValue.lo = q11EdgeS002G024082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082P02.a.hi = N3.frac (1621118213051) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1621118213051 : Int) * 1099511627776 = (1621118213051 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G024082P02AtanValue.hi = q11EdgeS002G024082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082P02_exact : edge (q11EdgeS002G024082X - pinnedEdge 2) q11EdgeS002G024082Y = q11EdgeS002G024082P02 := by
  rw [q11EdgeS002G024082P02U_exact]
  exact q11EdgeS002G024082P02AtU_exact

end Li2Lean.P0.Q11Data
end
