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
def q11EdgeS002G024082E2U : Rat := ((19626376093321459201 : Rat) / 50322585762570245000)
def q11EdgeS002G024082E2LogArgument : Rat := ((469778238431231193228865899403907558401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082E2AtanArgument : Rat := ((19626376093321459201 : Rat) / 9196934265000000000)
theorem q11EdgeS002G024082E2U_exact : q11EdgeS002G024082X - 2 = q11EdgeS002G024082E2U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 1 - (2 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (19626376093321459201 : Int) * 50322585762570245000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082X - (2 : Rat)) = N3.frac (19626376093321459201) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082E2U = N3.frac (19626376093321459201) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19626376093321459201 : Int) * 50322585762570245000 = (19626376093321459201 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X - (2 : Rat)) = q11EdgeS002G024082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082E2LogArgument_exact : q11EdgeS002G024082E2U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082E2LogArgument := by
  have hBridge1 : q11EdgeS002G024082E2U = N3.frac (19626376093321459201) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19626376093321459201 : Int) * (19626376093321459201 : Int) * (2532362637831237526480028559360025000000 : Int) = (385194638556500103003865899403907558401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082E2U * q11EdgeS002G024082E2U) = N3.frac (385194638556500103003865899403907558401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2U ^ 2) = (q11EdgeS002G024082E2U * q11EdgeS002G024082E2U) := pow_two q11EdgeS002G024082E2U
  have hBridge8 : (q11EdgeS002G024082E2U ^ 2) = N3.frac (385194638556500103003865899403907558401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((385194638556500103003865899403907558401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (469778238431231193228865899403907558401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082E2U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (469778238431231193228865899403907558401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082E2LogArgument = N3.frac (469778238431231193228865899403907558401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (469778238431231193228865899403907558401 : Int) * 2532362637831237526480028559360025000000 = (469778238431231193228865899403907558401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082E2U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082E2AtanArgument_exact : q11EdgeS002G024082E2U / q11EdgeS002G024082Y = q11EdgeS002G024082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G024082E2U = N3.frac (19626376093321459201) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19626376093321459201 : Int) * 10064517152514049 * (9196934265000000000 : Int) = (19626376093321459201 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082E2U / q11EdgeS002G024082Y) = N3.frac (19626376093321459201) (9196934265000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082E2AtanArgument = N3.frac (19626376093321459201) (9196934265000000000) := rfl
  have hInt10 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19626376093321459201 : Int) * 9196934265000000000 = (19626376093321459201 : Int) * 9196934265000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082E2U / q11EdgeS002G024082Y) = q11EdgeS002G024082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082E2LogK : Int := -2
def q11EdgeS002G024082E2LogDown : Rat := ((815880992579 : Rat) / 1099511627776)
def q11EdgeS002G024082E2LogUp : Rat := ((203970248145 : Rat) / 274877906944)
def q11EdgeS002G024082E2LogY : Rat := ((-283630635197 : Rat) / 1915392620355)
theorem q11EdgeS002G024082E2LogK_exact : logRed q11EdgeS002G024082E2LogArgument = q11EdgeS002G024082E2LogK := by
  have hBridge1 : q11EdgeS002G024082E2LogArgument = N3.frac (469778238431231193228865899403907558401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (952657756544016690572499858453824001601 : Int) * 469778238431231193228865899403907558401 + (-176727407051138868439454515784063996457 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082E2LogArgument.num = (469778238431231193228865899403907558401 : Int) ∧ q11EdgeS002G024082E2LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (952657756544016690572499858453824001601) (-176727407051138868439454515784063996457) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 469778238431231193228865899403907558401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (469778238431231193228865899403907558401 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 469778238431231193228865899403907558401 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (469778238431231193228865899403907558401 : Int) * 4 * (633090659457809381620007139840006250000 : Int) = (469778238431231193228865899403907558401 : Int) * 2532362637831237526480028559360025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G024082E2LogArgument / pow2z (-2 : Int)) = N3.frac (469778238431231193228865899403907558401) (633090659457809381620007139840006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (633090659457809381620007139840006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633090659457809381620007139840006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (469778238431231193228865899403907558401 : Int) * 3 ≤ (4 : Int) * 633090659457809381620007139840006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1123027922537543946793430861148302324797 rfl
  have hBridge43 : (q11EdgeS002G024082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (633090659457809381620007139840006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633090659457809381620007139840006249999 rfl
  have hInt46 : (2 : Int) * 633090659457809381620007139840006250000 ≤ (469778238431231193228865899403907558401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143153396378074816446583418531710175203 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (128 : Int) - 130 = -2 := rfl
  have he : (Nat.log2 q11EdgeS002G024082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 469778238431231193228865899403907558401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS002G024082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS002G024082E2LogDown_exact : rdn (q11EdgeS002G024082E2LogArgument / pow2z q11EdgeS002G024082E2LogK) = q11EdgeS002G024082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G024082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G024082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G024082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G024082E2LogArgument = N3.frac (469778238431231193228865899403907558401) (2532362637831237526480028559360025000000) := rfl
  have hInt11 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (469778238431231193228865899403907558401 : Int) * 4 * (633090659457809381620007139840006250000 : Int) = (469778238431231193228865899403907558401 : Int) * 2532362637831237526480028559360025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082E2LogArgument / pow2z q11EdgeS002G024082E2LogK) = N3.frac (469778238431231193228865899403907558401) (633090659457809381620007139840006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (633090659457809381620007139840006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (815880992579 : Int) * 633090659457809381620007139840006250000 ≤ (469778238431231193228865899403907558401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333657653747510106277513128949674996176 rfl
  have hInt19 : (469778238431231193228865899403907558401 : Int) * 1099511627776 < ((815880992579 : Int)+1) * 633090659457809381620007139840006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299433005710299275342494010890331253823 rfl
  have hBridge20 : (rdn (q11EdgeS002G024082E2LogArgument / pow2z q11EdgeS002G024082E2LogK)) = N3.frac (815880992579) 1099511627776 := root129_rdn_cert (815880992579 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G024082E2LogDown = N3.frac (815880992579) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (815880992579 : Int) * 1099511627776 = (815880992579 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G024082E2LogArgument / pow2z q11EdgeS002G024082E2LogK)) = q11EdgeS002G024082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G024082E2LogUp_exact : rup (q11EdgeS002G024082E2LogArgument / pow2z q11EdgeS002G024082E2LogK) = q11EdgeS002G024082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G024082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G024082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G024082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G024082E2LogArgument = N3.frac (469778238431231193228865899403907558401) (2532362637831237526480028559360025000000) := rfl
  have hInt18 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (469778238431231193228865899403907558401 : Int) * 4 * (633090659457809381620007139840006250000 : Int) = (469778238431231193228865899403907558401 : Int) * 2532362637831237526480028559360025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G024082E2LogArgument / pow2z q11EdgeS002G024082E2LogK) = N3.frac (469778238431231193228865899403907558401) (633090659457809381620007139840006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (633090659457809381620007139840006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((815880992580 : Int)-1) * 633090659457809381620007139840006250000 < (469778238431231193228865899403907558401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333657653747510106277513128949674996175 rfl
  have hInt26 : (469778238431231193228865899403907558401 : Int) * 1099511627776 ≤ (815880992580 : Int) * 633090659457809381620007139840006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299433005710299275342494010890331253824 rfl
  have hBridge27 : (rup (q11EdgeS002G024082E2LogArgument / pow2z q11EdgeS002G024082E2LogK)) = N3.frac (815880992580) 1099511627776 := root129_rup_cert (815880992580 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G024082E2LogUp = N3.frac (203970248145) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (815880992580 : Int) * 274877906944 = (203970248145 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G024082E2LogArgument / pow2z q11EdgeS002G024082E2LogK)) = q11EdgeS002G024082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G024082E2LogY_exact : logCoordinate q11EdgeS002G024082E2LogDown = q11EdgeS002G024082E2LogY := by
  have hBridge1 : q11EdgeS002G024082E2LogDown = N3.frac (815880992579) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((815880992579 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283630635197 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082E2LogDown - (1 : Rat)) = N3.frac (-283630635197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((815880992579 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915392620355 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082E2LogDown + (1 : Rat)) = N3.frac (1915392620355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283630635197 : Int) * 1099511627776 * (1915392620355 : Int) = (-283630635197 : Int) * 1099511627776 * (1915392620355 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082E2LogDown - (1 : Rat)) / (q11EdgeS002G024082E2LogDown + (1 : Rat))) = N3.frac (-283630635197) (1915392620355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082E2LogDown = ((q11EdgeS002G024082E2LogDown - (1 : Rat)) / (q11EdgeS002G024082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082E2LogDown = N3.frac (-283630635197) (1915392620355) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt23 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283630635197 : Int) * 1915392620355 = (-283630635197 : Int) * 1915392620355 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082E2LogDown = q11EdgeS002G024082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082E2LogH0 : Rat := ((2455016667524127227831367821685805120580317196430333412292826468353456738056292160832396699932158149651445883567183569962508 : Rat) / 2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625)
def q11EdgeS002G024082E2LogH1 : Rat := ((224377375768424644484209216179980418990161369410107982240806723818542344459233330806841952459729587 : Rat) / 664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625)
def q11EdgeS002G024082E2LogH2 : Rat := ((36788660966666904710258423644645179112613710576620814439854771570082934368 : Rat) / 181058237913853427335146134220708952127813676520389822718963365448474640625)
def q11EdgeS002G024082E2LogH3 : Rat := ((50208546799520525643602009700447008445141559293389 : Rat) / 345462339507686356163032597145995864808830169049375)
def q11EdgeS002G024082E2LogH4 : Rat := ((1521482771341281778542428 : Rat) / 13452005930404774921195425)
def q11EdgeS002G024082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082E2LogP1 : Rat := ((80446337222253695228809 : Rat) / 3668728890110393160326025)
def q11EdgeS002G024082E2LogP2 : Rat := ((6471613172476560381140826888126316450863558481 : Rat) / 13459571669130637253105166122571267460084292300625)
def q11EdgeS002G024082E2LogP3 : Rat := ((520617575645028442696454588281217347264690683970740251056477247479129 : Rat) / 49379519431050934727767127514738805125767366323742678923353645122311265625)
def q11EdgeS002G024082E2LogP4 : Rat := ((41881777054172130463915741149213170078438667381183375930814878074729240040120358150107027361 : Rat) / 181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625)
def q11EdgeS002G024082E2LogP5 : Rat := ((3369235560367178176347030739709778603362663679184335207749474184232437704458297013163627037075777161416187718443049 : Rat) / 664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625)
def q11EdgeS002G024082E2LogP6 : Rat := ((271042660070506912701370989584594987252371454304869075441400011608964596207078021260268900069387693941139842300761284925576782985290598641 : Rat) / 2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625)
theorem q11EdgeS002G024082E2LogH6_exact : hsum (q11EdgeS002G024082E2LogY ^ 2) 6 0 = q11EdgeS002G024082E2LogH6 := by
  have hBridge1 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt2 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge6 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge8 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082E2LogH5_exact : hsum (q11EdgeS002G024082E2LogY ^ 2) 5 1 = q11EdgeS002G024082E2LogH5 := by
  have hBridge1 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt2 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge6 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge8 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80446337222253695228809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3668728890110393160326025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH6)) = q11EdgeS002G024082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 5 0 q11EdgeS002G024082E2LogH6 q11EdgeS002G024082E2LogH5 q11EdgeS002G024082E2LogH6_exact hBridge32
theorem q11EdgeS002G024082E2LogH4_exact : hsum (q11EdgeS002G024082E2LogY ^ 2) 4 2 = q11EdgeS002G024082E2LogH4 := by
  have hBridge1 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt2 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge6 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge8 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E2LogH4 = N3.frac (1521482771341281778542428) (13452005930404774921195425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40356017791214324763586275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80446337222253695228809 : Int) * (1 : Int) * (40356017791214324763586275 : Int) = (80446337222253695228809 : Int) * 3668728890110393160326025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH5) = N3.frac (80446337222253695228809) (40356017791214324763586275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40356017791214324763586275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13452005930404774921195425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40356017791214324763586275 + (80446337222253695228809 : Int) * 9) * (13452005930404774921195425 : Int) = (1521482771341281778542428 : Int) * 9 * 40356017791214324763586275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH5)) = N3.frac (1521482771341281778542428) (13452005930404774921195425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13452005930404774921195425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13452005930404774921195425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1521482771341281778542428 : Int) * 13452005930404774921195425 = (1521482771341281778542428 : Int) * 13452005930404774921195425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH5)) = q11EdgeS002G024082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 4 1 q11EdgeS002G024082E2LogH5 q11EdgeS002G024082E2LogH4 q11EdgeS002G024082E2LogH5_exact hBridge32
theorem q11EdgeS002G024082E2LogH3_exact : hsum (q11EdgeS002G024082E2LogY ^ 2) 3 3 = q11EdgeS002G024082E2LogH3 := by
  have hBridge1 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt2 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge6 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge8 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E2LogH3 = N3.frac (50208546799520525643602009700447008445141559293389) (345462339507686356163032597145995864808830169049375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E2LogH4 = N3.frac (1521482771341281778542428) (13452005930404774921195425) := rfl
  have hInt19 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13452005930404774921195425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49351762786812336594718942449427980686975738435625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80446337222253695228809 : Int) * (1521482771341281778542428 : Int) * (49351762786812336594718942449427980686975738435625 : Int) = (122397716101169864126152464431289679737974408252 : Int) * 3668728890110393160326025 * 13452005930404774921195425 := rfl
  have hBridge23 : ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH4) = N3.frac (122397716101169864126152464431289679737974408252) (49351762786812336594718942449427980686975738435625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49351762786812336594718942449427980686975738435625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (345462339507686356163032597145995864808830169049375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49351762786812336594718942449427980686975738435625 + (122397716101169864126152464431289679737974408252 : Int) * 7) * (345462339507686356163032597145995864808830169049375 : Int) = (50208546799520525643602009700447008445141559293389 : Int) * 7 * 49351762786812336594718942449427980686975738435625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH4)) = N3.frac (50208546799520525643602009700447008445141559293389) (345462339507686356163032597145995864808830169049375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (345462339507686356163032597145995864808830169049375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345462339507686356163032597145995864808830169049375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50208546799520525643602009700447008445141559293389 : Int) * 345462339507686356163032597145995864808830169049375 = (50208546799520525643602009700447008445141559293389 : Int) * 345462339507686356163032597145995864808830169049375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH4)) = q11EdgeS002G024082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 3 2 q11EdgeS002G024082E2LogH4 q11EdgeS002G024082E2LogH3 q11EdgeS002G024082E2LogH4_exact hBridge32
theorem q11EdgeS002G024082E2LogH2_exact : hsum (q11EdgeS002G024082E2LogY ^ 2) 2 4 = q11EdgeS002G024082E2LogH2 := by
  have hBridge1 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt2 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge6 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge8 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E2LogH2 = N3.frac (36788660966666904710258423644645179112613710576620814439854771570082934368) (181058237913853427335146134220708952127813676520389822718963365448474640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E2LogH3 = N3.frac (50208546799520525643602009700447008445141559293389) (345462339507686356163032597145995864808830169049375) := rfl
  have hInt19 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345462339507686356163032597145995864808830169049375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (181058237913853427335146134220708952127813676520389822718963365448474640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80446337222253695228809 : Int) * (50208546799520525643602009700447008445141559293389 : Int) * (181058237913853427335146134220708952127813676520389822718963365448474640625 : Int) = (577013383896219243229196800503388687050975272542849896062098480388006243 : Int) * 3668728890110393160326025 * 345462339507686356163032597145995864808830169049375 := rfl
  have hBridge23 : ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH3) = N3.frac (577013383896219243229196800503388687050975272542849896062098480388006243) (181058237913853427335146134220708952127813676520389822718963365448474640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181058237913853427335146134220708952127813676520389822718963365448474640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181058237913853427335146134220708952127813676520389822718963365448474640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 181058237913853427335146134220708952127813676520389822718963365448474640625 + (577013383896219243229196800503388687050975272542849896062098480388006243 : Int) * 5) * (181058237913853427335146134220708952127813676520389822718963365448474640625 : Int) = (36788660966666904710258423644645179112613710576620814439854771570082934368 : Int) * 5 * 181058237913853427335146134220708952127813676520389822718963365448474640625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH3)) = N3.frac (36788660966666904710258423644645179112613710576620814439854771570082934368) (181058237913853427335146134220708952127813676520389822718963365448474640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181058237913853427335146134220708952127813676520389822718963365448474640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181058237913853427335146134220708952127813676520389822718963365448474640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36788660966666904710258423644645179112613710576620814439854771570082934368 : Int) * 181058237913853427335146134220708952127813676520389822718963365448474640625 = (36788660966666904710258423644645179112613710576620814439854771570082934368 : Int) * 181058237913853427335146134220708952127813676520389822718963365448474640625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH3)) = q11EdgeS002G024082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 2 3 q11EdgeS002G024082E2LogH3 q11EdgeS002G024082E2LogH2 q11EdgeS002G024082E2LogH3_exact hBridge32
theorem q11EdgeS002G024082E2LogH1_exact : hsum (q11EdgeS002G024082E2LogY ^ 2) 1 5 = q11EdgeS002G024082E2LogH1 := by
  have hBridge1 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt2 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge6 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge8 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E2LogH1 = N3.frac (224377375768424644484209216179980418990161369410107982240806723818542344459233330806841952459729587) (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E2LogH2 = N3.frac (36788660966666904710258423644645179112613710576620814439854771570082934368) (181058237913853427335146134220708952127813676520389822718963365448474640625) := rfl
  have hInt19 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181058237913853427335146134220708952127813676520389822718963365448474640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80446337222253695228809 : Int) * (36788660966666904710258423644645179112613710576620814439854771570082934368 : Int) * (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 : Int) = (2959513026079647425429904638795821184065961189290139430535610311278021032117624063909595889807712 : Int) * 3668728890110393160326025 * 181058237913853427335146134220708952127813676520389822718963365448474640625 := rfl
  have hBridge23 : ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH2) = N3.frac (2959513026079647425429904638795821184065961189290139430535610311278021032117624063909595889807712) (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 + (2959513026079647425429904638795821184065961189290139430535610311278021032117624063909595889807712 : Int) * 3) * (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 : Int) = (224377375768424644484209216179980418990161369410107982240806723818542344459233330806841952459729587 : Int) * 3 * 664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH2)) = N3.frac (224377375768424644484209216179980418990161369410107982240806723818542344459233330806841952459729587) (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (224377375768424644484209216179980418990161369410107982240806723818542344459233330806841952459729587 : Int) * 664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 = (224377375768424644484209216179980418990161369410107982240806723818542344459233330806841952459729587 : Int) * 664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH2)) = q11EdgeS002G024082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 1 4 q11EdgeS002G024082E2LogH2 q11EdgeS002G024082E2LogH1 q11EdgeS002G024082E2LogH2_exact hBridge32
theorem q11EdgeS002G024082E2LogH0_exact : hsum (q11EdgeS002G024082E2LogY ^ 2) 0 6 = q11EdgeS002G024082E2LogH0 := by
  have hBridge1 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt2 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge6 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge8 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082E2LogH0 = N3.frac (2455016667524127227831367821685805120580317196430333412292826468353456738056292160832396699932158149651445883567183569962508) (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082E2LogH1 = N3.frac (224377375768424644484209216179980418990161369410107982240806723818542344459233330806841952459729587) (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625) := rfl
  have hInt19 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80446337222253695228809 : Int) * (224377375768424644484209216179980418990161369410107982240806723818542344459233330806841952459729587 : Int) * (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 : Int) = (18050338036111023799557290321194899368325580901083710632110255031543455749189858531943929545664059688444758711932232071883 : Int) * 3668728890110393160326025 * 664253588227034991176337934623553793418286224662453528430813340521792970281347120228797069709765625 := rfl
  have hBridge23 : ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH1) = N3.frac (18050338036111023799557290321194899368325580901083710632110255031543455749189858531943929545664059688444758711932232071883) (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 + (18050338036111023799557290321194899368325580901083710632110255031543455749189858531943929545664059688444758711932232071883 : Int) * 1) * (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 : Int) = (2455016667524127227831367821685805120580317196430333412292826468353456738056292160832396699932158149651445883567183569962508 : Int) * 1 * 2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH1)) = N3.frac (2455016667524127227831367821685805120580317196430333412292826468353456738056292160832396699932158149651445883567183569962508) (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2455016667524127227831367821685805120580317196430333412292826468353456738056292160832396699932158149651445883567183569962508 : Int) * 2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 = (2455016667524127227831367821685805120580317196430333412292826468353456738056292160832396699932158149651445883567183569962508 : Int) * 2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082E2LogY ^ 2) * q11EdgeS002G024082E2LogH1)) = q11EdgeS002G024082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 0 5 q11EdgeS002G024082E2LogH1 q11EdgeS002G024082E2LogH0 q11EdgeS002G024082E2LogH1_exact hBridge32
theorem q11EdgeS002G024082E2LogP0_exact : (q11EdgeS002G024082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082E2LogP0 := by
  have hBridge1 : q11EdgeS002G024082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082E2LogP1_exact : (q11EdgeS002G024082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082E2LogP1 := by
  have hBridge1 : q11EdgeS002G024082E2LogP1 = N3.frac (80446337222253695228809) (3668728890110393160326025) := rfl
  have hBridge2 : q11EdgeS002G024082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt4 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge8 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge10 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80446337222253695228809 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1 * 3668728890110393160326025 := rfl
  have hBridge15 : (q11EdgeS002G024082E2LogP0 * (q11EdgeS002G024082E2LogY ^ 2)) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80446337222253695228809 : Int) * 3668728890110393160326025 = (80446337222253695228809 : Int) * 3668728890110393160326025 := rfl
  have hBridge19 : (q11EdgeS002G024082E2LogP0 * (q11EdgeS002G024082E2LogY ^ 2)) = q11EdgeS002G024082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 0 q11EdgeS002G024082E2LogP0 q11EdgeS002G024082E2LogP1 q11EdgeS002G024082E2LogP0_exact hBridge19
theorem q11EdgeS002G024082E2LogP2_exact : (q11EdgeS002G024082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082E2LogP2 := by
  have hBridge1 : q11EdgeS002G024082E2LogP2 = N3.frac (6471613172476560381140826888126316450863558481) (13459571669130637253105166122571267460084292300625) := rfl
  have hBridge2 : q11EdgeS002G024082E2LogP1 = N3.frac (80446337222253695228809) (3668728890110393160326025) := rfl
  have hBridge3 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt4 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge8 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge10 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge9.trans hBridge8
  have hInt11 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13459571669130637253105166122571267460084292300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80446337222253695228809 : Int) * (80446337222253695228809 : Int) * (13459571669130637253105166122571267460084292300625 : Int) = (6471613172476560381140826888126316450863558481 : Int) * 3668728890110393160326025 * 3668728890110393160326025 := rfl
  have hBridge15 : (q11EdgeS002G024082E2LogP1 * (q11EdgeS002G024082E2LogY ^ 2)) = N3.frac (6471613172476560381140826888126316450863558481) (13459571669130637253105166122571267460084292300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13459571669130637253105166122571267460084292300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13459571669130637253105166122571267460084292300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6471613172476560381140826888126316450863558481 : Int) * 13459571669130637253105166122571267460084292300625 = (6471613172476560381140826888126316450863558481 : Int) * 13459571669130637253105166122571267460084292300625 := rfl
  have hBridge19 : (q11EdgeS002G024082E2LogP1 * (q11EdgeS002G024082E2LogY ^ 2)) = q11EdgeS002G024082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 1 q11EdgeS002G024082E2LogP1 q11EdgeS002G024082E2LogP2 q11EdgeS002G024082E2LogP1_exact hBridge19
theorem q11EdgeS002G024082E2LogP3_exact : (q11EdgeS002G024082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082E2LogP3 := by
  have hBridge1 : q11EdgeS002G024082E2LogP3 = N3.frac (520617575645028442696454588281217347264690683970740251056477247479129) (49379519431050934727767127514738805125767366323742678923353645122311265625) := rfl
  have hBridge2 : q11EdgeS002G024082E2LogP2 = N3.frac (6471613172476560381140826888126316450863558481) (13459571669130637253105166122571267460084292300625) := rfl
  have hBridge3 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt4 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge8 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge10 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge9.trans hBridge8
  have hInt11 : (13459571669130637253105166122571267460084292300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49379519431050934727767127514738805125767366323742678923353645122311265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6471613172476560381140826888126316450863558481 : Int) * (80446337222253695228809 : Int) * (49379519431050934727767127514738805125767366323742678923353645122311265625 : Int) = (520617575645028442696454588281217347264690683970740251056477247479129 : Int) * 13459571669130637253105166122571267460084292300625 * 3668728890110393160326025 := rfl
  have hBridge15 : (q11EdgeS002G024082E2LogP2 * (q11EdgeS002G024082E2LogY ^ 2)) = N3.frac (520617575645028442696454588281217347264690683970740251056477247479129) (49379519431050934727767127514738805125767366323742678923353645122311265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49379519431050934727767127514738805125767366323742678923353645122311265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49379519431050934727767127514738805125767366323742678923353645122311265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (520617575645028442696454588281217347264690683970740251056477247479129 : Int) * 49379519431050934727767127514738805125767366323742678923353645122311265625 = (520617575645028442696454588281217347264690683970740251056477247479129 : Int) * 49379519431050934727767127514738805125767366323742678923353645122311265625 := rfl
  have hBridge19 : (q11EdgeS002G024082E2LogP2 * (q11EdgeS002G024082E2LogY ^ 2)) = q11EdgeS002G024082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 2 q11EdgeS002G024082E2LogP2 q11EdgeS002G024082E2LogP3 q11EdgeS002G024082E2LogP2_exact hBridge19
theorem q11EdgeS002G024082E2LogP4_exact : (q11EdgeS002G024082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082E2LogP4 := by
  have hBridge1 : q11EdgeS002G024082E2LogP4 = N3.frac (41881777054172130463915741149213170078438667381183375930814878074729240040120358150107027361) (181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625) := rfl
  have hBridge2 : q11EdgeS002G024082E2LogP3 = N3.frac (520617575645028442696454588281217347264690683970740251056477247479129) (49379519431050934727767127514738805125767366323742678923353645122311265625) := rfl
  have hBridge3 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt4 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge8 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge10 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge9.trans hBridge8
  have hInt11 : (49379519431050934727767127514738805125767366323742678923353645122311265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (520617575645028442696454588281217347264690683970740251056477247479129 : Int) * (80446337222253695228809 : Int) * (181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625 : Int) = (41881777054172130463915741149213170078438667381183375930814878074729240040120358150107027361 : Int) * 49379519431050934727767127514738805125767366323742678923353645122311265625 * 3668728890110393160326025 := rfl
  have hBridge15 : (q11EdgeS002G024082E2LogP3 * (q11EdgeS002G024082E2LogY ^ 2)) = N3.frac (41881777054172130463915741149213170078438667381183375930814878074729240040120358150107027361) (181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41881777054172130463915741149213170078438667381183375930814878074729240040120358150107027361 : Int) * 181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625 = (41881777054172130463915741149213170078438667381183375930814878074729240040120358150107027361 : Int) * 181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625 := rfl
  have hBridge19 : (q11EdgeS002G024082E2LogP3 * (q11EdgeS002G024082E2LogY ^ 2)) = q11EdgeS002G024082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 3 q11EdgeS002G024082E2LogP3 q11EdgeS002G024082E2LogP4 q11EdgeS002G024082E2LogP3_exact hBridge19
theorem q11EdgeS002G024082E2LogP5_exact : (q11EdgeS002G024082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082E2LogP5 := by
  have hBridge1 : q11EdgeS002G024082E2LogP5 = N3.frac (3369235560367178176347030739709778603362663679184335207749474184232437704458297013163627037075777161416187718443049) (664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625) := rfl
  have hBridge2 : q11EdgeS002G024082E2LogP4 = N3.frac (41881777054172130463915741149213170078438667381183375930814878074729240040120358150107027361) (181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625) := rfl
  have hBridge3 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt4 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge8 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge10 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge9.trans hBridge8
  have hInt11 : (181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41881777054172130463915741149213170078438667381183375930814878074729240040120358150107027361 : Int) * (80446337222253695228809 : Int) * (664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625 : Int) = (3369235560367178176347030739709778603362663679184335207749474184232437704458297013163627037075777161416187718443049 : Int) * 181160069516464088502637618533696489114078061271578235026585456505943537349458305516944655375390625 * 3668728890110393160326025 := rfl
  have hBridge15 : (q11EdgeS002G024082E2LogP4 * (q11EdgeS002G024082E2LogY ^ 2)) = N3.frac (3369235560367178176347030739709778603362663679184335207749474184232437704458297013163627037075777161416187718443049) (664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3369235560367178176347030739709778603362663679184335207749474184232437704458297013163627037075777161416187718443049 : Int) * 664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625 = (3369235560367178176347030739709778603362663679184335207749474184232437704458297013163627037075777161416187718443049 : Int) * 664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625 := rfl
  have hBridge19 : (q11EdgeS002G024082E2LogP4 * (q11EdgeS002G024082E2LogY ^ 2)) = q11EdgeS002G024082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 4 q11EdgeS002G024082E2LogP4 q11EdgeS002G024082E2LogP5 q11EdgeS002G024082E2LogP4_exact hBridge19
theorem q11EdgeS002G024082E2LogP6_exact : (q11EdgeS002G024082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082E2LogP6 := by
  have hBridge1 : q11EdgeS002G024082E2LogP6 = N3.frac (271042660070506912701370989584594987252371454304869075441400011608964596207078021260268900069387693941139842300761284925576782985290598641) (2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625) := rfl
  have hBridge2 : q11EdgeS002G024082E2LogP5 = N3.frac (3369235560367178176347030739709778603362663679184335207749474184232437704458297013163627037075777161416187718443049) (664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625) := rfl
  have hBridge3 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hInt4 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge8 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge10 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge9.trans hBridge8
  have hInt11 : (664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3369235560367178176347030739709778603362663679184335207749474184232437704458297013163627037075777161416187718443049 : Int) * (80446337222253695228809 : Int) * (2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625 : Int) = (271042660070506912701370989584594987252371454304869075441400011608964596207078021260268900069387693941139842300761284925576782985290598641 : Int) * 664627180769458964735948326735802787603270440598886282271104421815067258811027900627396210105407479080818488596886728515625 * 3668728890110393160326025 := rfl
  have hBridge15 : (q11EdgeS002G024082E2LogP5 * (q11EdgeS002G024082E2LogY ^ 2)) = N3.frac (271042660070506912701370989584594987252371454304869075441400011608964596207078021260268900069387693941139842300761284925576782985290598641) (2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271042660070506912701370989584594987252371454304869075441400011608964596207078021260268900069387693941139842300761284925576782985290598641 : Int) * 2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625 = (271042660070506912701370989584594987252371454304869075441400011608964596207078021260268900069387693941139842300761284925576782985290598641 : Int) * 2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625 := rfl
  have hBridge19 : (q11EdgeS002G024082E2LogP5 * (q11EdgeS002G024082E2LogY ^ 2)) = q11EdgeS002G024082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2LogY ^ 2) 5 q11EdgeS002G024082E2LogP5 q11EdgeS002G024082E2LogP6 q11EdgeS002G024082E2LogP5_exact hBridge19
def q11EdgeS002G024082E2LogPositive : QI := ⟨((-1852289234251 : Rat) / 1099511627776), ((-1852289234175 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082E2LogPositive_exact : logPos q11EdgeS002G024082E2LogArgument q11EdgeS002G024082E2LogK = q11EdgeS002G024082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082E2LogArgument q11EdgeS002G024082E2LogK q11EdgeS002G024082E2LogDown q11EdgeS002G024082E2LogUp q11EdgeS002G024082E2LogY q11EdgeS002G024082E2LogH0 q11EdgeS002G024082E2LogP6 q11EdgeS002G024082E2LogPositive
    q11EdgeS002G024082E2LogDown_exact q11EdgeS002G024082E2LogUp_exact q11EdgeS002G024082E2LogY_exact q11EdgeS002G024082E2LogH0_exact q11EdgeS002G024082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E2LogDown = N3.frac (815880992579) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082E2LogUp = N3.frac (203970248145) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G024082E2LogY = N3.frac (-283630635197) (1915392620355) := rfl
  have hBridge7 : q11EdgeS002G024082E2LogH0 = N3.frac (2455016667524127227831367821685805120580317196430333412292826468353456738056292160832396699932158149651445883567183569962508) (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625) := rfl
  have hBridge8 : q11EdgeS002G024082E2LogP6 = N3.frac (271042660070506912701370989584594987252371454304869075441400011608964596207078021260268900069387693941139842300761284925576782985290598641) (2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (815880992579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815880992578 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915392620355 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915392620354 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283630635197 : Int) * 1 < (0 : Int) * 1915392620355 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283630635196 rfl
  have hBridge16 : q11EdgeS002G024082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G024082E2LogY) = N3.frac (283630635197) (1915392620355) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283630635197) (1915392620355))
  have hInt18 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283630635197 : Int) * (2455016667524127227831367821685805120580317196430333412292826468353456738056292160832396699932158149651445883567183569962508 : Int) * (4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875 : Int) = (-696317936829090366952853592066091137708550543679277686687106859385585153325565788719504360257644622792699780105631180172768233515194076 : Int) * 1915392620355 * 2436966329488016204031810531364610221211991615529249701660716213321913282307102302300452770386494089963001124855251337890625 := rfl
  have hBridge22 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0) = N3.frac (-696317936829090366952853592066091137708550543679277686687106859385585153325565788719504360257644622792699780105631180172768233515194076) (4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-696317936829090366952853592066091137708550543679277686687106859385585153325565788719504360257644622792699780105631180172768233515194076 : Int) * (4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875 : Int) = (-1392635873658180733905707184132182275417101087358555373374213718771170306651131577439008720515289245585399560211262360345536467030388152 : Int) * 1 * 4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0)) = N3.frac (-1392635873658180733905707184132182275417101087358555373374213718771170306651131577439008720515289245585399560211262360345536467030388152) (4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4670372579362237652236124104333067445740311501102804626031240632079197489138902630481780210035880158863859525706683015452598269503732040735408816190321044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283630635197 : Int) * (271042660070506912701370989584594987252371454304869075441400011608964596207078021260268900069387693941139842300761284925576782985290598641 : Int) * (4670372579362237652236124104333067445740311501102804626031240632079197489138902630481780210035880158863859525706683015452598269503732040735408816190321044921875 : Int) = (76876001841282424455269280948627147400372233329080675957366398443613802401698156117387938585704949007380521801969333160107243829713794400179214967277 : Int) * 1915392620355 * 2438336939241536828519981731060691844585767431992536959693355199096494583684700139062722117342507985233476148064514826672818393773951948789306640625 := rfl
  have hBridge32 : ((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) = N3.frac (76876001841282424455269280948627147400372233329080675957366398443613802401698156117387938585704949007380521801969333160107243829713794400179214967277) (4670372579362237652236124104333067445740311501102804626031240632079197489138902630481780210035880158863859525706683015452598269503732040735408816190321044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915392620355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283630635197 : Int) * (-283630635197 : Int) * (3668728890110393160326025 : Int) = (80446337222253695228809 : Int) * 1915392620355 * 1915392620355 := rfl
  have hBridge37 : (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) = N3.frac (80446337222253695228809) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G024082E2LogY ^ 2) = (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogY) := pow_two q11EdgeS002G024082E2LogY
  have hBridge39 : (q11EdgeS002G024082E2LogY ^ 2) = N3.frac (80446337222253695228809) (3668728890110393160326025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3668728890110393160326025 - (80446337222253695228809 : Int) * 1) * (3668728890110393160326025 : Int) = (3588282552888139465097216 : Int) * 1 * 3668728890110393160326025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2)) = N3.frac (3588282552888139465097216) (3668728890110393160326025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4670372579362237652236124104333067445740311501102804626031240632079197489138902630481780210035880158863859525706683015452598269503732040735408816190321044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3668728890110393160326025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4567962622473426492272044680172203909958725766135813017663243234188380580956564755937950229006692691285374201830649187616810695603376578043957162803200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3588282552888139465097216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (76876001841282424455269280948627147400372233329080675957366398443613802401698156117387938585704949007380521801969333160107243829713794400179214967277 : Int) * 3668728890110393160326025 * (4567962622473426492272044680172203909958725766135813017663243234188380580956564755937950229006692691285374201830649187616810695603376578043957162803200000000000 : Int) = (76876001841282424455269280948627147400372233329080675957366398443613802401698156117387938585704949007380521801969333160107243829713794400179214967277 : Int) * 4670372579362237652236124104333067445740311501102804626031240632079197489138902630481780210035880158863859525706683015452598269503732040735408816190321044921875 * (3588282552888139465097216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2))) = N3.frac (76876001841282424455269280948627147400372233329080675957366398443613802401698156117387938585704949007380521801969333160107243829713794400179214967277) (4567962622473426492272044680172203909958725766135813017663243234188380580956564755937950229006692691285374201830649187616810695603376578043957162803200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4567962622473426492272044680172203909958725766135813017663243234188380580956564755937950229006692691285374201830649187616810695603376578043957162803200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2283981311236713246136022340086101954979362883067906508831621617094190290478282377968975114503346345642687100915324593808405347801688289021978581401600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (76876001841282424455269280948627147400372233329080675957366398443613802401698156117387938585704949007380521801969333160107243829713794400179214967277 : Int) * (2283981311236713246136022340086101954979362883067906508831621617094190290478282377968975114503346345642687100915324593808405347801688289021978581401600000000000 : Int) = (76876001841282424455269280948627147400372233329080675957366398443613802401698156117387938585704949007380521801969333160107243829713794400179214967277 : Int) * 1 * 4567962622473426492272044680172203909958725766135813017663243234188380580956564755937950229006692691285374201830649187616810695603376578043957162803200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2)))) = N3.frac (76876001841282424455269280948627147400372233329080675957366398443613802401698156117387938585704949007380521801969333160107243829713794400179214967277) (2283981311236713246136022340086101954979362883067906508831621617094190290478282377968975114503346345642687100915324593808405347801688289021978581401600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G024082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G024082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G024082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G024082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((203970248145 : Int) * 1099511627776 - (815880992579 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G024082E2LogUp - q11EdgeS002G024082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815880992579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (815880992579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (815880992579 : Int) = (1 : Int) * 1099511627776 * (815880992579 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G024082E2LogUp - q11EdgeS002G024082E2LogDown) / q11EdgeS002G024082E2LogDown) = N3.frac (1) (815880992579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2283981311236713246136022340086101954979362883067906508831621617094190290478282377968975114503346345642687100915324593808405347801688289021978581401600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5024758884720769141499249148189424300954598342749394319429567557607218639052221231531745251907361960413911622013714106378491765163714235848352879083520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1392635873658180733905707184132182275417101087358555373374213718771170306651131577439008720515289245585399560211262360345536467030388152 : Int) * 2283981311236713246136022340086101954979362883067906508831621617094190290478282377968975114503346345642687100915324593808405347801688289021978581401600000000000 - (76876001841282424455269280948627147400372233329080675957366398443613802401698156117387938585704949007380521801969333160107243829713794400179214967277 : Int) * 4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875) * (5024758884720769141499249148189424300954598342749394319429567557607218639052221231531745251907361960413911622013714106378491765163714235848352879083520000000000 : Int) = (-1499151302561261569883533720107723445412589456032704830684686782778923285017884426735049504267315624419078824173026417375828904670921470685020742451927741303459 : Int) * 4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875 * 2283981311236713246136022340086101954979362883067906508831621617094190290478282377968975114503346345642687100915324593808405347801688289021978581401600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2))))) = N3.frac (-1499151302561261569883533720107723445412589456032704830684686782778923285017884426735049504267315624419078824173026417375828904670921470685020742451927741303459) (5024758884720769141499249148189424300954598342749394319429567557607218639052221231531745251907361960413911622013714106378491765163714235848352879083520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G024082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5024758884720769141499249148189424300954598342749394319429567557607218639052221231531745251907361960413911622013714106378491765163714235848352879083520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1499151302561261569883533720107723445412589456032704830684686782778923285017884426735049504267315624419078824173026417375828904670921470685020742451927741303459 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 5024758884720769141499249148189424300954598342749394319429567557607218639052221231531745251907361960413911622013714106378491765163714235848352879083520000000000) * (245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000 : Int) = (-413327451681481169068242973506494782366606054882722603160516305819284523936888263017026750949401122019388089184632409510797015385489007335098831857990637082949438150839 : Int) * 5024758884720769141499249148189424300954598342749394319429567557607218639052221231531745251907361960413911622013714106378491765163714235848352879083520000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2))))) + ((q11EdgeS002G024082E2LogK : Rat) * L2.hi)) = N3.frac (-413327451681481169068242973506494782366606054882722603160516305819284523936888263017026750949401122019388089184632409510797015385489007335098831857990637082949438150839) (245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2283981311236713246136022340086101954979362883067906508831621617094190290478282377968975114503346345642687100915324593808405347801688289021978581401600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1392635873658180733905707184132182275417101087358555373374213718771170306651131577439008720515289245585399560211262360345536467030388152 : Int) * 2283981311236713246136022340086101954979362883067906508831621617094190290478282377968975114503346345642687100915324593808405347801688289021978581401600000000000 + (76876001841282424455269280948627147400372233329080675957366398443613802401698156117387938585704949007380521801969333160107243829713794400179214967277 : Int) * 4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875) * (25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000 : Int) = (-7495756511115035808909455262522693046193150037355335020183659042832555659329918480837888086754043473209885242702760607235819193832247989171400235455695977237201 : Int) * 4667747323554957662611189889445345685520452824416859296211021223000692640940279538630317576373506061075953829536312380164443717138671875 * 2283981311236713246136022340086101954979362883067906508831621617094190290478282377968975114503346345642687100915324593808405347801688289021978581401600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2))))) = N3.frac (-7495756511115035808909455262522693046193150037355335020183659042832555659329918480837888086754043473209885242702760607235819193832247989171400235455695977237201) (25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815880992579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7495756511115035808909455262522693046193150037355335020183659042832555659329918480837888086754043473209885242702760607235819193832247989171400235455695977237201 : Int) * 815880992579 + (1 : Int) * 25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000) * (25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000 : Int) = (-7495756511084242354162841389443018684533532324256493350111367856736028433165361837696993820425700152698471701613717662821307443917757818495468172121295977237201 : Int) * 25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000 * 815880992579 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2))))) + ((q11EdgeS002G024082E2LogUp - q11EdgeS002G024082E2LogDown) / q11EdgeS002G024082E2LogDown)) = N3.frac (-7495756511084242354162841389443018684533532324256493350111367856736028433165361837696993820425700152698471701613717662821307443917757818495468172121295977237201) (25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G024082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7495756511084242354162841389443018684533532324256493350111367856736028433165361837696993820425700152698471701613717662821307443917757818495468172121295977237201 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000) * (245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000 : Int) = (-413327451664664123215654352413303315238242700904315132005031813235436067539248067982316537206223385869854496686873737209410529099776246827350585199885364898978954471241 : Int) * 25123794423603845707496245740947121504772991713746971597147837788036093195261106157658726259536809802069558110068570531892458825818571179241764395417600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2))))) + ((q11EdgeS002G024082E2LogUp - q11EdgeS002G024082E2LogDown) / q11EdgeS002G024082E2LogDown)) + ((q11EdgeS002G024082E2LogK : Rat) * L2.lo)) = N3.frac (-413327451664664123215654352413303315238242700904315132005031813235436067539248067982316537206223385869854496686873737209410529099776246827350585199885364898978954471241) (245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1852289234251 : Int) * 245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000 ≤ (-413327451681481169068242973506494782366606054882722603160516305819284523936888263017026750949401122019388089184632409510797015385489007335098831857990637082949438150839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86222668758284646953618077731760158261896273937780001455836890168567877498826555448580187809351402740700256192478793302565003636019317881290075782994923666375689895936 rfl
  have hInt115 : (-413327451681481169068242973506494782366606054882722603160516305819284523936888263017026750949401122019388089184632409510797015385489007335098831857990637082949438150839 : Int) * 1099511627776 < ((-1852289234251 : Int)+1) * 245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159126886159721658783649947082176575183152473266780268047559963230222095111145184372305810818937755482635272226159590797947289584865166290992779641005076333624310104063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2))))) + ((q11EdgeS002G024082E2LogK : Rat) * L2.hi))) = N3.frac (-1852289234251) 1099511627776 := root129_rdn_cert (-1852289234251 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1852289234175 : Int)-1) * 245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000 < (-413327451664664123215654352413303315238242700904315132005031813235436067539248067982316537206223385869854496686873737209410529099776246827350585199885364898978954471241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175543509671156238128754829826892821468924399962281819493689345533651899531286002096368979343983366394235038512619583457280530318405948423355881947915968959214711209983 rfl
  have hInt119 : (-413327451664664123215654352413303315238242700904315132005031813235436067539248067982316537206223385869854496686873737209410529099776246827350585199885364898978954471241 : Int) * 1099511627776 ≤ (-1852289234175 : Int) * 245349554918006305737268024813936733445048747204560269503396853398789972609971739820885998628289158223335528418638384100512293220884484172282855424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69806045246850067608513194987043911976124347242278450009707507865138073078685737724517019284305791829100489906018800643231762902478535748926973476084031040785288790016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2))))) + ((q11EdgeS002G024082E2LogUp - q11EdgeS002G024082E2LogDown) / q11EdgeS002G024082E2LogDown)) + ((q11EdgeS002G024082E2LogK : Rat) * L2.lo))) = N3.frac (-1852289234175) 1099511627776 := root129_rup_cert (-1852289234175 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G024082E2LogPositive.lo = N3.frac (-1852289234251) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G024082E2LogPositive.hi = N3.frac (-1852289234175) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1852289234251 : Int) * 1099511627776 = (-1852289234251 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2))))) + ((q11EdgeS002G024082E2LogK : Rat) * L2.hi))) = q11EdgeS002G024082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1852289234175 : Int) * 1099511627776 = (-1852289234175 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G024082E2LogY * q11EdgeS002G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082E2LogY) * q11EdgeS002G024082E2LogP6) / ((1 : Rat) - (q11EdgeS002G024082E2LogY ^ 2))))) + ((q11EdgeS002G024082E2LogUp - q11EdgeS002G024082E2LogDown) / q11EdgeS002G024082E2LogDown)) + ((q11EdgeS002G024082E2LogK : Rat) * L2.lo))) = q11EdgeS002G024082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G024082E2LogValue : QI := ⟨((-1852289234251 : Rat) / 1099511627776), ((-1852289234175 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G024082E2LogValue_exact : logI q11EdgeS002G024082E2LogArgument = q11EdgeS002G024082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082E2LogArgument q11EdgeS002G024082E2LogK q11EdgeS002G024082E2LogPositive q11EdgeS002G024082E2LogValue q11EdgeS002G024082E2LogK_exact q11EdgeS002G024082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E2LogArgument = N3.frac (469778238431231193228865899403907558401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (469778238431231193228865899403907558401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469778238431231193228865899403907558400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082E2LogPositive.lo = N3.frac (-1852289234251) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G024082E2LogPositive.hi = N3.frac (-1852289234175) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G024082E2LogValue.lo = N3.frac (-1852289234251) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G024082E2LogValue.hi = N3.frac (-1852289234175) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1852289234251 : Int) * 1099511627776 = (-1852289234251 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G024082E2LogPositive.lo = q11EdgeS002G024082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1852289234175 : Int) * 1099511627776 = (-1852289234175 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G024082E2LogPositive.hi = q11EdgeS002G024082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082E2AtanMagnitude : Rat := ((19626376093321459201 : Rat) / 9196934265000000000)
def q11EdgeS002G024082E2AtanReduced : Rat := ((9196934265000000000 : Rat) / 19626376093321459201)
def q11EdgeS002G024082E2AtanRatio : Rat := ((-1232507563321459201 : Rat) / 48449686451642918402)
def q11EdgeS002G024082E2AtanDown : Rat := ((-13985192645 : Rat) / 549755813888)
def q11EdgeS002G024082E2AtanUp : Rat := ((-27970385289 : Rat) / 1099511627776)
def q11EdgeS002G024082E2AtanIndex : Nat := 2
theorem q11EdgeS002G024082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082E2AtanArgument = q11EdgeS002G024082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082E2AtanArgument = N3.frac (19626376093321459201) (9196934265000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (0 : Int) * 9196934265000000000 ≤ (19626376093321459201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19626376093321459201 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082E2AtanMagnitude = N3.frac (19626376093321459201) (9196934265000000000) := rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19626376093321459201 : Int) * 9196934265000000000 = (19626376093321459201 : Int) * 9196934265000000000 := rfl
  have hBridge11 : q11EdgeS002G024082E2AtanArgument = q11EdgeS002G024082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082E2AtanMagnitude = q11EdgeS002G024082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G024082E2AtanMagnitude = N3.frac (19626376093321459201) (9196934265000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (1 : Int) * 9196934265000000000 < (19626376093321459201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10429441828321459200 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19626376093321459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19626376093321459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9196934265000000000 * (19626376093321459201 : Int) = (9196934265000000000 : Int) * 1 * (19626376093321459201 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082E2AtanMagnitude) = N3.frac (9196934265000000000) (19626376093321459201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082E2AtanReduced = N3.frac (9196934265000000000) (19626376093321459201) := rfl
  have hInt14 : (19626376093321459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19626376093321459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9196934265000000000 : Int) * 19626376093321459201 = (9196934265000000000 : Int) * 19626376093321459201 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082E2AtanMagnitude) = q11EdgeS002G024082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082E2AtanIndex_exact : atIdx q11EdgeS002G024082E2AtanReduced = q11EdgeS002G024082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G024082E2AtanReduced = N3.frac (9196934265000000000) (19626376093321459201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19626376093321459201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19626376093321459200 rfl
  have hInt12 : (1 : Int) * 19626376093321459201 ≤ (9196934265000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53949098026678540799 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G024082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (19626376093321459201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19626376093321459200 rfl
  have hInt24 : (3 : Int) * 19626376093321459201 ≤ (9196934265000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14696345840035622397 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G024082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (19626376093321459201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19626376093321459200 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (9196934265000000000 : Int) * 8 < (5 : Int) * 19626376093321459201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24556406346607296004 rfl
  have hBridge37 : q11EdgeS002G024082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G024082E2AtanIndex]
theorem q11EdgeS002G024082E2AtanRatio_exact : (q11EdgeS002G024082E2AtanReduced - (q11EdgeS002G024082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082E2AtanReduced * ((q11EdgeS002G024082E2AtanIndex : Rat) / 4)) = q11EdgeS002G024082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G024082E2AtanReduced = N3.frac (9196934265000000000) (19626376093321459201) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G024082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G024082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G024082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19626376093321459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39252752186642918402 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9196934265000000000 : Int) * 2 - (1 : Int) * 19626376093321459201) * (39252752186642918402 : Int) = (-1232507563321459201 : Int) * 19626376093321459201 * 2 := rfl
  have hBridge16 : (q11EdgeS002G024082E2AtanReduced - ((q11EdgeS002G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1232507563321459201) (39252752186642918402) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19626376093321459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19626376093321459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9196934265000000000 : Int) * (1 : Int) * (19626376093321459201 : Int) = (4598467132500000000 : Int) * 19626376093321459201 * 2 := rfl
  have hBridge22 : (q11EdgeS002G024082E2AtanReduced * ((q11EdgeS002G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (4598467132500000000) (19626376093321459201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19626376093321459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19626376093321459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 19626376093321459201 + (4598467132500000000 : Int) * 1) * (19626376093321459201 : Int) = (24224843225821459201 : Int) * 1 * 19626376093321459201 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082E2AtanReduced * ((q11EdgeS002G024082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (24224843225821459201) (19626376093321459201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (39252752186642918402 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19626376093321459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48449686451642918402 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24224843225821459201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1232507563321459201 : Int) * 19626376093321459201 * (48449686451642918402 : Int) = (-1232507563321459201 : Int) * 39252752186642918402 * (24224843225821459201 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082E2AtanReduced - ((q11EdgeS002G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082E2AtanReduced * ((q11EdgeS002G024082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1232507563321459201) (48449686451642918402) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082E2AtanRatio = N3.frac (-1232507563321459201) (48449686451642918402) := rfl
  have hInt35 : (48449686451642918402 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (48449686451642918402 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1232507563321459201 : Int) * 48449686451642918402 = (-1232507563321459201 : Int) * 48449686451642918402 := rfl
  have hBridge38 : ((q11EdgeS002G024082E2AtanReduced - ((q11EdgeS002G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082E2AtanReduced * ((q11EdgeS002G024082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082E2AtanDown_exact : rdn q11EdgeS002G024082E2AtanRatio = q11EdgeS002G024082E2AtanDown := by
  have hBridge1 : q11EdgeS002G024082E2AtanRatio = N3.frac (-1232507563321459201) (48449686451642918402) := rfl
  have hInt2 : 0 < (48449686451642918402 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-27970385290 : Int) * 48449686451642918402 ≤ (-1232507563321459201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38336381960888739604 rfl
  have hInt4 : (-1232507563321459201 : Int) * 1099511627776 < ((-27970385290 : Int)+1) * 48449686451642918402 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10113304490754178797 rfl
  have hBridge5 : (rdn q11EdgeS002G024082E2AtanRatio) = N3.frac (-27970385290) 1099511627776 := root129_rdn_cert (-27970385290 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27970385290 : Int) * 549755813888 = (-13985192645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082E2AtanRatio) = q11EdgeS002G024082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082E2AtanUp_exact : rup q11EdgeS002G024082E2AtanRatio = q11EdgeS002G024082E2AtanUp := by
  have hBridge1 : q11EdgeS002G024082E2AtanRatio = N3.frac (-1232507563321459201) (48449686451642918402) := rfl
  have hInt2 : 0 < (48449686451642918402 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-27970385289 : Int)-1) * 48449686451642918402 < (-1232507563321459201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38336381960888739603 rfl
  have hInt4 : (-1232507563321459201 : Int) * 1099511627776 ≤ (-27970385289 : Int) * 48449686451642918402 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10113304490754178798 rfl
  have hBridge5 : (rup q11EdgeS002G024082E2AtanRatio) = N3.frac (-27970385289) 1099511627776 := root129_rup_cert (-27970385289 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082E2AtanUp = N3.frac (-27970385289) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27970385289 : Int) * 1099511627776 = (-27970385289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082E2AtanRatio) = q11EdgeS002G024082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082E2AtanH0 : Rat := ((1747180954480648761551289609772439004594079668464871093511236414600910364630703898073133060143693068394495952063428902457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G024082E2AtanH1 : Rat := ((1926646522957520573234171011047756335702970004270957369606995829474163590259797218764676492010591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G024082E2AtanH2 : Rat := ((19122801878143092396779345260438099457432039636558652172546173621882198637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G024082E2AtanH3 : Rat := ((9038492157385800074789560019561801817618296453839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G024082E2AtanH4 : Rat := ((3322785733420370371577759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G024082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082E2AtanP1 : Rat := ((195585613317762096025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G024082E2AtanP2 : Rat := ((38253732136885157779401726320201320800625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G024082E2AtanP3 : Rat := ((7481879661686069599481535366290336738210473405705031130015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G024082E2AtanP4 : Rat := ((1463348022400560299679443938272359978196899494711837947752539599964764291000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G024082E2AtanP5 : Rat := ((286209820458547852568308439126675928724213046367775166963739459623864623557440300883435294093759765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G024082E2AtanP6 : Rat := ((55978523271951655286253322699532465277458180218758171259255081053164497689576282851650955533690341488197359122812744140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G024082E2AtanH6_exact : hsum (-q11EdgeS002G024082E2AtanDown ^ 2) 6 0 = q11EdgeS002G024082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge8 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (-195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082E2AtanH5_exact : hsum (-q11EdgeS002G024082E2AtanDown ^ 2) 5 1 = q11EdgeS002G024082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge8 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (-195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-195585613317762096025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH6)) = q11EdgeS002G024082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E2AtanDown ^ 2) 5 0 q11EdgeS002G024082E2AtanH6 q11EdgeS002G024082E2AtanH5 q11EdgeS002G024082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7009c6e3931a907d : q11EdgeS002G024082E2AtanH4 = N3.frac (3322785733420370371577759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanH4_exact : hsum (-q11EdgeS002G024082E2AtanDown ^ 2) 4 2 = q11EdgeS002G024082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge8 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (-195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E2AtanH4 = N3.frac (3322785733420370371577759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7009c6e3931a907d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-195585613317762096025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-195585613317762096025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH5) = N3.frac (-195585613317762096025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-195585613317762096025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322785733420370371577759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH5)) = N3.frac (3322785733420370371577759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322785733420370371577759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322785733420370371577759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH5)) = q11EdgeS002G024082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E2AtanDown ^ 2) 4 1 q11EdgeS002G024082E2AtanH5 q11EdgeS002G024082E2AtanH4 q11EdgeS002G024082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f4a000b9bf821a61 : q11EdgeS002G024082E2AtanH3 = N3.frac (9038492157385800074789560019561801817618296453839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanH3_exact : hsum (-q11EdgeS002G024082E2AtanDown ^ 2) 3 3 = q11EdgeS002G024082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge8 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (-195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E2AtanH3 = N3.frac (9038492157385800074789560019561801817618296453839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f4a000b9bf821a61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E2AtanH4 = N3.frac (3322785733420370371577759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7009c6e3931a907d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-195585613317762096025 : Int) * (3322785733420370371577759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-649889085594533085105697552885623786112307975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH4) = N3.frac (-649889085594533085105697552885623786112307975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-649889085594533085105697552885623786112307975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038492157385800074789560019561801817618296453839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH4)) = N3.frac (9038492157385800074789560019561801817618296453839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038492157385800074789560019561801817618296453839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038492157385800074789560019561801817618296453839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH4)) = q11EdgeS002G024082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E2AtanDown ^ 2) 3 2 q11EdgeS002G024082E2AtanH4 q11EdgeS002G024082E2AtanH3 q11EdgeS002G024082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_812362c73e34baf1 : q11EdgeS002G024082E2AtanH2 = N3.frac (19122801878143092396779345260438099457432039636558652172546173621882198637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanH2_exact : hsum (-q11EdgeS002G024082E2AtanDown ^ 2) 2 4 = q11EdgeS002G024082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge8 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (-195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E2AtanH2 = N3.frac (19122801878143092396779345260438099457432039636558652172546173621882198637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_812362c73e34baf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E2AtanH3 = N3.frac (9038492157385800074789560019561801817618296453839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f4a000b9bf821a61
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-195585613317762096025 : Int) * (9038492157385800074789560019561801817618296453839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1767799032070084397959597958763019352486886859531871672868705297889975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH3) = N3.frac (-1767799032070084397959597958763019352486886859531871672868705297889975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1767799032070084397959597958763019352486886859531871672868705297889975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19122801878143092396779345260438099457432039636558652172546173621882198637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH3)) = N3.frac (19122801878143092396779345260438099457432039636558652172546173621882198637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19122801878143092396779345260438099457432039636558652172546173621882198637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19122801878143092396779345260438099457432039636558652172546173621882198637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH3)) = q11EdgeS002G024082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E2AtanDown ^ 2) 2 3 q11EdgeS002G024082E2AtanH3 q11EdgeS002G024082E2AtanH2 q11EdgeS002G024082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_875a9120429b9ca6 : q11EdgeS002G024082E2AtanH1 = N3.frac (1926646522957520573234171011047756335702970004270957369606995829474163590259797218764676492010591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanH1_exact : hsum (-q11EdgeS002G024082E2AtanDown ^ 2) 1 5 = q11EdgeS002G024082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge8 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (-195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E2AtanH1 = N3.frac (1926646522957520573234171011047756335702970004270957369606995829474163590259797218764676492010591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_875a9120429b9ca6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E2AtanH2 = N3.frac (19122801878143092396779345260438099457432039636558652172546173621882198637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_812362c73e34baf1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-195585613317762096025 : Int) * (19122801878143092396779345260438099457432039636558652172546173621882198637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-748028986738133926961856628675455208064154574303528274904996334167490425077652545105703623585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH2) = N3.frac (-748028986738133926961856628675455208064154574303528274904996334167490425077652545105703623585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-748028986738133926961856628675455208064154574303528274904996334167490425077652545105703623585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926646522957520573234171011047756335702970004270957369606995829474163590259797218764676492010591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH2)) = N3.frac (1926646522957520573234171011047756335702970004270957369606995829474163590259797218764676492010591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926646522957520573234171011047756335702970004270957369606995829474163590259797218764676492010591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926646522957520573234171011047756335702970004270957369606995829474163590259797218764676492010591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH2)) = q11EdgeS002G024082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E2AtanDown ^ 2) 1 4 q11EdgeS002G024082E2AtanH2 q11EdgeS002G024082E2AtanH1 q11EdgeS002G024082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b8ef65af9859bc4 : q11EdgeS002G024082E2AtanH0 = N3.frac (1747180954480648761551289609772439004594079668464871093511236414600910364630703898073133060143693068394495952063428902457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanH0_exact : hsum (-q11EdgeS002G024082E2AtanDown ^ 2) 0 6 = q11EdgeS002G024082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge8 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (-195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082E2AtanH0 = N3.frac (1747180954480648761551289609772439004594079668464871093511236414600910364630703898073133060143693068394495952063428902457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b8ef65af9859bc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082E2AtanH1 = N3.frac (1926646522957520573234171011047756335702970004270957369606995829474163590259797218764676492010591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_875a9120429b9ca6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-195585613317762096025 : Int) * (1926646522957520573234171011047756335702970004270957369606995829474163590259797218764676492010591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-376824341839180471710376749130554888816927658812397105606294464195887378740386964312476792962710106559612562659000775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH1) = N3.frac (-376824341839180471710376749130554888816927658812397105606294464195887378740386964312476792962710106559612562659000775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-376824341839180471710376749130554888816927658812397105606294464195887378740386964312476792962710106559612562659000775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747180954480648761551289609772439004594079668464871093511236414600910364630703898073133060143693068394495952063428902457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH1)) = N3.frac (1747180954480648761551289609772439004594079668464871093511236414600910364630703898073133060143693068394495952063428902457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747180954480648761551289609772439004594079668464871093511236414600910364630703898073133060143693068394495952063428902457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747180954480648761551289609772439004594079668464871093511236414600910364630703898073133060143693068394495952063428902457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082E2AtanDown ^ 2)) * q11EdgeS002G024082E2AtanH1)) = q11EdgeS002G024082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082E2AtanDown ^ 2) 0 5 q11EdgeS002G024082E2AtanH1 q11EdgeS002G024082E2AtanH0 q11EdgeS002G024082E2AtanH1_exact hBridge33
theorem q11EdgeS002G024082E2AtanP0_exact : (q11EdgeS002G024082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G024082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2f440e9dad548869 : q11EdgeS002G024082E2AtanP1 = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanP1_exact : (q11EdgeS002G024082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G024082E2AtanP1 = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f440e9dad548869
  have hBridge2 : q11EdgeS002G024082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge10 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (195585613317762096025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E2AtanP0 * (q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195585613317762096025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (195585613317762096025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E2AtanP0 * (q11EdgeS002G024082E2AtanDown ^ 2)) = q11EdgeS002G024082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2AtanDown ^ 2) 0 q11EdgeS002G024082E2AtanP0 q11EdgeS002G024082E2AtanP1 q11EdgeS002G024082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0eb42920e748df91 : q11EdgeS002G024082E2AtanP2 = N3.frac (38253732136885157779401726320201320800625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanP2_exact : (q11EdgeS002G024082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G024082E2AtanP2 = N3.frac (38253732136885157779401726320201320800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0eb42920e748df91
  have hBridge2 : q11EdgeS002G024082E2AtanP1 = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f440e9dad548869
  have hBridge3 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge10 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195585613317762096025 : Int) * (195585613317762096025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (38253732136885157779401726320201320800625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E2AtanP1 * (q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (38253732136885157779401726320201320800625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38253732136885157779401726320201320800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (38253732136885157779401726320201320800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E2AtanP1 * (q11EdgeS002G024082E2AtanDown ^ 2)) = q11EdgeS002G024082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2AtanDown ^ 2) 1 q11EdgeS002G024082E2AtanP1 q11EdgeS002G024082E2AtanP2 q11EdgeS002G024082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0ca4c85ab883f6c8 : q11EdgeS002G024082E2AtanP3 = N3.frac (7481879661686069599481535366290336738210473405705031130015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanP3_exact : (q11EdgeS002G024082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G024082E2AtanP3 = N3.frac (7481879661686069599481535366290336738210473405705031130015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ca4c85ab883f6c8
  have hBridge2 : q11EdgeS002G024082E2AtanP2 = N3.frac (38253732136885157779401726320201320800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0eb42920e748df91
  have hBridge3 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge10 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38253732136885157779401726320201320800625 : Int) * (195585613317762096025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7481879661686069599481535366290336738210473405705031130015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E2AtanP2 * (q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (7481879661686069599481535366290336738210473405705031130015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7481879661686069599481535366290336738210473405705031130015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7481879661686069599481535366290336738210473405705031130015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E2AtanP2 * (q11EdgeS002G024082E2AtanDown ^ 2)) = q11EdgeS002G024082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2AtanDown ^ 2) 2 q11EdgeS002G024082E2AtanP2 q11EdgeS002G024082E2AtanP3 q11EdgeS002G024082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1758e720cdae3781 : q11EdgeS002G024082E2AtanP4 = N3.frac (1463348022400560299679443938272359978196899494711837947752539599964764291000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanP4_exact : (q11EdgeS002G024082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G024082E2AtanP4 = N3.frac (1463348022400560299679443938272359978196899494711837947752539599964764291000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1758e720cdae3781
  have hBridge2 : q11EdgeS002G024082E2AtanP3 = N3.frac (7481879661686069599481535366290336738210473405705031130015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ca4c85ab883f6c8
  have hBridge3 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge10 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7481879661686069599481535366290336738210473405705031130015625 : Int) * (195585613317762096025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1463348022400560299679443938272359978196899494711837947752539599964764291000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E2AtanP3 * (q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (1463348022400560299679443938272359978196899494711837947752539599964764291000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1463348022400560299679443938272359978196899494711837947752539599964764291000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1463348022400560299679443938272359978196899494711837947752539599964764291000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E2AtanP3 * (q11EdgeS002G024082E2AtanDown ^ 2)) = q11EdgeS002G024082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2AtanDown ^ 2) 3 q11EdgeS002G024082E2AtanP3 q11EdgeS002G024082E2AtanP4 q11EdgeS002G024082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d62f17681cadd635 : q11EdgeS002G024082E2AtanP5 = N3.frac (286209820458547852568308439126675928724213046367775166963739459623864623557440300883435294093759765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanP5_exact : (q11EdgeS002G024082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G024082E2AtanP5 = N3.frac (286209820458547852568308439126675928724213046367775166963739459623864623557440300883435294093759765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d62f17681cadd635
  have hBridge2 : q11EdgeS002G024082E2AtanP4 = N3.frac (1463348022400560299679443938272359978196899494711837947752539599964764291000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1758e720cdae3781
  have hBridge3 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge10 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1463348022400560299679443938272359978196899494711837947752539599964764291000390625 : Int) * (195585613317762096025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (286209820458547852568308439126675928724213046367775166963739459623864623557440300883435294093759765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E2AtanP4 * (q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (286209820458547852568308439126675928724213046367775166963739459623864623557440300883435294093759765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286209820458547852568308439126675928724213046367775166963739459623864623557440300883435294093759765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (286209820458547852568308439126675928724213046367775166963739459623864623557440300883435294093759765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E2AtanP4 * (q11EdgeS002G024082E2AtanDown ^ 2)) = q11EdgeS002G024082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2AtanDown ^ 2) 4 q11EdgeS002G024082E2AtanP4 q11EdgeS002G024082E2AtanP5 q11EdgeS002G024082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e34d4d6de959cdeb : q11EdgeS002G024082E2AtanP6 = N3.frac (55978523271951655286253322699532465277458180218758171259255081053164497689576282851650955533690341488197359122812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanP6_exact : (q11EdgeS002G024082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G024082E2AtanP6 = N3.frac (55978523271951655286253322699532465277458180218758171259255081053164497689576282851650955533690341488197359122812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e34d4d6de959cdeb
  have hBridge2 : q11EdgeS002G024082E2AtanP5 = N3.frac (286209820458547852568308439126675928724213046367775166963739459623864623557440300883435294093759765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d62f17681cadd635
  have hBridge3 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13985192645 : Int) * (-13985192645 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195585613317762096025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082E2AtanDown ^ 2) = (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanDown) := pow_two q11EdgeS002G024082E2AtanDown
  have hBridge10 : (q11EdgeS002G024082E2AtanDown ^ 2) = N3.frac (195585613317762096025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286209820458547852568308439126675928724213046367775166963739459623864623557440300883435294093759765625 : Int) * (195585613317762096025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (55978523271951655286253322699532465277458180218758171259255081053164497689576282851650955533690341488197359122812744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082E2AtanP5 * (q11EdgeS002G024082E2AtanDown ^ 2)) = N3.frac (55978523271951655286253322699532465277458180218758171259255081053164497689576282851650955533690341488197359122812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55978523271951655286253322699532465277458180218758171259255081053164497689576282851650955533690341488197359122812744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (55978523271951655286253322699532465277458180218758171259255081053164497689576282851650955533690341488197359122812744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082E2AtanP5 * (q11EdgeS002G024082E2AtanDown ^ 2)) = q11EdgeS002G024082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082E2AtanDown ^ 2) 5 q11EdgeS002G024082E2AtanP5 q11EdgeS002G024082E2AtanP6 q11EdgeS002G024082E2AtanP5_exact hBridge19
def q11EdgeS002G024082E2AtanSeries : QI := ⟨((-96004005722137726695096612787680166088826274917995187675087324459377658530724993342526341586516954773408208062960326063699119184992187881883472585931111705 : Rat) / (9009 * 2 ^ 507)), ((-96004005718704641648870346603810328809304518872359707774408504592738622054319071888504086826089705642949038336323824361904862672485047990692654995315344103 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G024082E2AtanShifted : QI := ⟨((788752780819370273894080856571011360072694975581524131446954498671364940899064847030420259968529066045549270368872710905976118654863728392151286975373399192079044423256339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((157750556164201459282638591731048212515676843567052470667886663996979524351204280847670074145654636413414732537533230414801668642365167786336144854680485086177557379585993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G024082E2AtanPositive : QI := ⟨((407712651317744266546779587660196866999201887241832455061795521712801167889633161842969719499362144628740463409679979897948068063194697824188849578391168823575492418562103 : Rat) / (859165191650390625 * 2 ^ 507)), ((2038563256590358355262009666845949005185704057484726620480972948491064512336511212838543499934963565076159137425593020391589806736126880385486514250111176968630002390071021 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G024082E2AtanValue : QI := ⟨((1245287242951 : Rat) / 1099511627776), ((1245287242953 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2ce028b5c0838075 : q11EdgeS002G024082E2AtanSeries.lo = N3.frac (-96004005722137726695096612787680166088826274917995187675087324459377658530724993342526341586516954773408208062960326063699119184992187881883472585931111705) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d3198d3ab08caf0 : q11EdgeS002G024082E2AtanSeries.hi = N3.frac (-96004005718704641648870346603810328809304518872359707774408504592738622054319071888504086826089705642949038336323824361904862672485047990692654995315344103) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanSeries_exact : atser q11EdgeS002G024082E2AtanRatio = q11EdgeS002G024082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082E2AtanRatio q11EdgeS002G024082E2AtanDown q11EdgeS002G024082E2AtanUp q11EdgeS002G024082E2AtanH0 q11EdgeS002G024082E2AtanP6 q11EdgeS002G024082E2AtanSeries
    q11EdgeS002G024082E2AtanDown_exact q11EdgeS002G024082E2AtanUp_exact q11EdgeS002G024082E2AtanH0_exact q11EdgeS002G024082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E2AtanDown = N3.frac (-13985192645) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G024082E2AtanUp = N3.frac (-27970385289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082E2AtanH0 = N3.frac (1747180954480648761551289609772439004594079668464871093511236414600910364630703898073133060143693068394495952063428902457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b8ef65af9859bc4
  have hBridge7 : q11EdgeS002G024082E2AtanP6 = N3.frac (55978523271951655286253322699532465277458180218758171259255081053164497689576282851650955533690341488197359122812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e34d4d6de959cdeb
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-13985192645 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13985192644 rfl
  have hBridge11 : q11EdgeS002G024082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-13985192645 : Int) * (1747180954480648761551289609772439004594079668464871093511236414600910364630703898073133060143693068394495952063428902457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-24434662234086848854875454240854434090760244189958953657846450730332822241737588296505210144827918943248186747279738460122058828765 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanH0) = N3.frac (-24434662234086848854875454240854434090760244189958953657846450730332822241737588296505210144827918943248186747279738460122058828765) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G024082E2AtanDown) = N3.frac (13985192645) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13985192645) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13985192645 : Int) * (55978523271951655286253322699532465277458180218758171259255081053164497689576282851650955533690341488197359122812744140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (782870431940859624304885338224312978337026026290461267728584547723594987063381724103348569436988213488276061112784441067735595703125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G024082E2AtanDown) * q11EdgeS002G024082E2AtanP6) = N3.frac (782870431940859624304885338224312978337026026290461267728584547723594987063381724103348569436988213488276061112784441067735595703125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (782870431940859624304885338224312978337026026290461267728584547723594987063381724103348569436988213488276061112784441067735595703125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (782870431940859624304885338224312978337026026290461267728584547723594987063381724103348569436988213488276061112784441067735595703125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G024082E2AtanDown) * q11EdgeS002G024082E2AtanP6) / (13 : Rat)) = N3.frac (782870431940859624304885338224312978337026026290461267728584547723594987063381724103348569436988213488276061112784441067735595703125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-24434662234086848854875454240854434090760244189958953657846450730332822241737588296505210144827918943248186747279738460122058828765 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (782870431940859624304885338224312978337026026290461267728584547723594987063381724103348569436988213488276061112784441067735595703125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-96004005722137726695096612787680166088826274917995187675087324459377658530724993342526341586516954773408208062960326063699119184992187881883472585931111705 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanH0) - (((-q11EdgeS002G024082E2AtanDown) * q11EdgeS002G024082E2AtanP6) / (13 : Rat))) = N3.frac (-96004005722137726695096612787680166088826274917995187675087324459377658530724993342526341586516954773408208062960326063699119184992187881883472585931111705) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-24434662234086848854875454240854434090760244189958953657846450730332822241737588296505210144827918943248186747279738460122058828765 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (782870431940859624304885338224312978337026026290461267728584547723594987063381724103348569436988213488276061112784441067735595703125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-96004005722137726694011554369010134649539703839216289887112206386939079213653175159381438934447107703800966945720660399804368564289868646563591050286580455 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanH0) + (((-q11EdgeS002G024082E2AtanDown) * q11EdgeS002G024082E2AtanP6) / (13 : Rat))) = N3.frac (-96004005722137726694011554369010134649539703839216289887112206386939079213653175159381438934447107703800966945720660399804368564289868646563591050286580455) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27970385289 : Int) * 549755813888 - (-13985192645 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G024082E2AtanUp - q11EdgeS002G024082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-96004005722137726694011554369010134649539703839216289887112206386939079213653175159381438934447107703800966945720660399804368564289868646563591050286580455 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-96004005718704641648870346603810328809304518872359707774408504592738622054319071888504086826089705642949038336323824361904862672485047990692654995315344103 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanH0) + (((-q11EdgeS002G024082E2AtanDown) * q11EdgeS002G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G024082E2AtanUp - q11EdgeS002G024082E2AtanDown)) = N3.frac (-96004005718704641648870346603810328809304518872359707774408504592738622054319071888504086826089705642949038336323824361904862672485047990692654995315344103) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G024082E2AtanSeries.lo = N3.frac (-96004005722137726695096612787680166088826274917995187675087324459377658530724993342526341586516954773408208062960326063699119184992187881883472585931111705) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ce028b5c0838075
  have hBridge53 : q11EdgeS002G024082E2AtanSeries.hi = N3.frac (-96004005718704641648870346603810328809304518872359707774408504592738622054319071888504086826089705642949038336323824361904862672485047990692654995315344103) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d3198d3ab08caf0
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-96004005722137726695096612787680166088826274917995187675087324459377658530724993342526341586516954773408208062960326063699119184992187881883472585931111705 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-96004005722137726695096612787680166088826274917995187675087324459377658530724993342526341586516954773408208062960326063699119184992187881883472585931111705 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanH0) - (((-q11EdgeS002G024082E2AtanDown) * q11EdgeS002G024082E2AtanP6) / (13 : Rat))) = q11EdgeS002G024082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-96004005718704641648870346603810328809304518872359707774408504592738622054319071888504086826089705642949038336323824361904862672485047990692654995315344103 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-96004005718704641648870346603810328809304518872359707774408504592738622054319071888504086826089705642949038336323824361904862672485047990692654995315344103 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G024082E2AtanDown * q11EdgeS002G024082E2AtanH0) + (((-q11EdgeS002G024082E2AtanDown) * q11EdgeS002G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G024082E2AtanUp - q11EdgeS002G024082E2AtanDown)) = q11EdgeS002G024082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3b05849b9e02614f : q11EdgeS002G024082E2AtanShifted.lo = N3.frac (788752780819370273894080856571011360072694975581524131446954498671364940899064847030420259968529066045549270368872710905976118654863728392151286975373399192079044423256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5dc063b89ca90b9b : q11EdgeS002G024082E2AtanShifted.hi = N3.frac (157750556164201459282638591731048212515676843567052470667886663996979524351204280847670074145654636413414732537533230414801668642365167786336144854680485086177557379585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanShifted_exact : atanS q11EdgeS002G024082E2AtanReduced = q11EdgeS002G024082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082E2AtanReduced q11EdgeS002G024082E2AtanRatio q11EdgeS002G024082E2AtanIndex q11EdgeS002G024082E2AtanSeries q11EdgeS002G024082E2AtanShifted
    q11EdgeS002G024082E2AtanIndex_exact q11EdgeS002G024082E2AtanRatio_exact q11EdgeS002G024082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G024082E2AtanSeries.lo = N3.frac (-96004005722137726695096612787680166088826274917995187675087324459377658530724993342526341586516954773408208062960326063699119184992187881883472585931111705) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ce028b5c0838075
  have hBridge9 : q11EdgeS002G024082E2AtanSeries.hi = N3.frac (-96004005718704641648870346603810328809304518872359707774408504592738622054319071888504086826089705642949038336323824361904862672485047990692654995315344103) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d3198d3ab08caf0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-96004005722137726695096612787680166088826274917995187675087324459377658530724993342526341586516954773408208062960326063699119184992187881883472585931111705 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (788752780819370273894080856571011360072694975581524131446954498671364940899064847030420259968529066045549270368872710905976118654863728392151286975373399192079044423256339 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G024082E2AtanSeries.lo) = N3.frac (788752780819370273894080856571011360072694975581524131446954498671364940899064847030420259968529066045549270368872710905976118654863728392151286975373399192079044423256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-96004005718704641648870346603810328809304518872359707774408504592738622054319071888504086826089705642949038336323824361904862672485047990692654995315344103 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (157750556164201459282638591731048212515676843567052470667886663996979524351204280847670074145654636413414732537533230414801668642365167786336144854680485086177557379585993 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G024082E2AtanSeries.hi) = N3.frac (157750556164201459282638591731048212515676843567052470667886663996979524351204280847670074145654636413414732537533230414801668642365167786336144854680485086177557379585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G024082E2AtanShifted.lo = N3.frac (788752780819370273894080856571011360072694975581524131446954498671364940899064847030420259968529066045549270368872710905976118654863728392151286975373399192079044423256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b05849b9e02614f
  have hBridge21 : q11EdgeS002G024082E2AtanShifted.hi = N3.frac (157750556164201459282638591731048212515676843567052470667886663996979524351204280847670074145654636413414732537533230414801668642365167786336144854680485086177557379585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5dc063b89ca90b9b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (788752780819370273894080856571011360072694975581524131446954498671364940899064847030420259968529066045549270368872710905976118654863728392151286975373399192079044423256339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (788752780819370273894080856571011360072694975581524131446954498671364940899064847030420259968529066045549270368872710905976118654863728392151286975373399192079044423256339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G024082E2AtanSeries.lo) = q11EdgeS002G024082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (157750556164201459282638591731048212515676843567052470667886663996979524351204280847670074145654636413414732537533230414801668642365167786336144854680485086177557379585993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (157750556164201459282638591731048212515676843567052470667886663996979524351204280847670074145654636413414732537533230414801668642365167786336144854680485086177557379585993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G024082E2AtanSeries.hi) = q11EdgeS002G024082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G024082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d5b4ba8502c2a20a : q11EdgeS002G024082E2AtanPositive.lo = N3.frac (407712651317744266546779587660196866999201887241832455061795521712801167889633161842969719499362144628740463409679979897948068063194697824188849578391168823575492418562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1af420cd7cbc395b : q11EdgeS002G024082E2AtanPositive.hi = N3.frac (2038563256590358355262009666845949005185704057484726620480972948491064512336511212838543499934963565076159137425593020391589806736126880385486514250111176968630002390071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082E2AtanPositive_exact : atanP q11EdgeS002G024082E2AtanMagnitude = q11EdgeS002G024082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082E2AtanMagnitude q11EdgeS002G024082E2AtanReduced q11EdgeS002G024082E2AtanShifted q11EdgeS002G024082E2AtanPositive
    q11EdgeS002G024082E2AtanReduced_exact q11EdgeS002G024082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E2AtanMagnitude = N3.frac (19626376093321459201) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (1 : Int) * 9196934265000000000 < (19626376093321459201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10429441828321459200 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082E2AtanShifted.lo = N3.frac (788752780819370273894080856571011360072694975581524131446954498671364940899064847030420259968529066045549270368872710905976118654863728392151286975373399192079044423256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b05849b9e02614f
  have hBridge24 : q11EdgeS002G024082E2AtanShifted.hi = N3.frac (157750556164201459282638591731048212515676843567052470667886663996979524351204280847670074145654636413414732537533230414801668642365167786336144854680485086177557379585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5dc063b89ca90b9b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (157750556164201459282638591731048212515676843567052470667886663996979524351204280847670074145654636413414732537533230414801668642365167786336144854680485086177557379585993 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (407712651317744266546779587660196866999201887241832455061795521712801167889633161842969719499362144628740463409679979897948068063194697824188849578391168823575492418562103 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082E2AtanShifted.hi) = N3.frac (407712651317744266546779587660196866999201887241832455061795521712801167889633161842969719499362144628740463409679979897948068063194697824188849578391168823575492418562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (788752780819370273894080856571011360072694975581524131446954498671364940899064847030420259968529066045549270368872710905976118654863728392151286975373399192079044423256339 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2038563256590358355262009666845949005185704057484726620480972948491064512336511212838543499934963565076159137425593020391589806736126880385486514250111176968630002390071021 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082E2AtanShifted.lo) = N3.frac (2038563256590358355262009666845949005185704057484726620480972948491064512336511212838543499934963565076159137425593020391589806736126880385486514250111176968630002390071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082E2AtanPositive.lo = N3.frac (407712651317744266546779587660196866999201887241832455061795521712801167889633161842969719499362144628740463409679979897948068063194697824188849578391168823575492418562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5b4ba8502c2a20a
  have hBridge46 : q11EdgeS002G024082E2AtanPositive.hi = N3.frac (2038563256590358355262009666845949005185704057484726620480972948491064512336511212838543499934963565076159137425593020391589806736126880385486514250111176968630002390071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1af420cd7cbc395b
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (407712651317744266546779587660196866999201887241832455061795521712801167889633161842969719499362144628740463409679979897948068063194697824188849578391168823575492418562103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (407712651317744266546779587660196866999201887241832455061795521712801167889633161842969719499362144628740463409679979897948068063194697824188849578391168823575492418562103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082E2AtanShifted.hi) = q11EdgeS002G024082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2038563256590358355262009666845949005185704057484726620480972948491064512336511212838543499934963565076159137425593020391589806736126880385486514250111176968630002390071021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2038563256590358355262009666845949005185704057484726620480972948491064512336511212838543499934963565076159137425593020391589806736126880385486514250111176968630002390071021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082E2AtanShifted.lo) = q11EdgeS002G024082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082E2AtanValue_exact : atanI q11EdgeS002G024082E2AtanArgument = q11EdgeS002G024082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082E2AtanArgument q11EdgeS002G024082E2AtanMagnitude q11EdgeS002G024082E2AtanPositive q11EdgeS002G024082E2AtanValue
    q11EdgeS002G024082E2AtanMagnitude_exact q11EdgeS002G024082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E2AtanArgument = N3.frac (19626376093321459201) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (0 : Int) * 9196934265000000000 ≤ (19626376093321459201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19626376093321459201 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082E2AtanPositive.lo = N3.frac (407712651317744266546779587660196866999201887241832455061795521712801167889633161842969719499362144628740463409679979897948068063194697824188849578391168823575492418562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5b4ba8502c2a20a
  have hBridge10 : q11EdgeS002G024082E2AtanPositive.hi = N3.frac (2038563256590358355262009666845949005185704057484726620480972948491064512336511212838543499934963565076159137425593020391589806736126880385486514250111176968630002390071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1af420cd7cbc395b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1245287242951 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (407712651317744266546779587660196866999201887241832455061795521712801167889633161842969719499362144628740463409679979897948068063194697824188849578391168823575492418562103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 141151330015237969208087916597291674132181084244668567704536030865615512446115328434151716594254967389469677076067302904003094927373968630772153869397433553964986875772928 rfl
  have hInt13 : (407712651317744266546779587660196866999201887241832455061795521712801167889633161842969719499362144628740463409679979897948068063194697824188849578391168823575492418562103 : Int) * 1099511627776 < ((1245287242951 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218833728414160738152127244275753257048479660296371113551017825764976154690233708003145405741732221963219997451583926096510067477678295846979759034077766446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS002G024082E2AtanPositive.lo) = N3.frac (1245287242951) 1099511627776 := root129_rdn_cert (1245287242951 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1245287242953 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2038563256590358355262009666845949005185704057484726620480972948491064512336511212838543499934963565076159137425593020391589806736126880385486514250111176968630002390071021 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 705756662519305681310512307303349453805196311606267325331637406498093464165342603351215371127366909944754681444156322057356423495094835772634640215623216577758799956279295 rfl
  have hInt17 : (2038563256590358355262009666845949005185704057484726620480972948491064512336511212838543499934963565076159137425593020391589806736126880385486514250111176968630002390071021 : Int) * 1099511627776 ≤ (1245287242953 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1094168629627687855490563497061875202098107411098931080946131876654864871516402578835270240552569036818693691194099822945209388530166486616124924301752783422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS002G024082E2AtanPositive.hi) = N3.frac (1245287242953) 1099511627776 := root129_rup_cert (1245287242953 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082E2AtanValue.lo = N3.frac (1245287242951) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G024082E2AtanValue.hi = N3.frac (1245287242953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1245287242951 : Int) * 1099511627776 = (1245287242951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082E2AtanPositive.lo) = q11EdgeS002G024082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1245287242953 : Int) * 1099511627776 = (1245287242953 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082E2AtanPositive.hi) = q11EdgeS002G024082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082E2 : EV := ⟨⟨((-35152538809 : Rat) / 68719476736), ((-562440620927 : Rat) / 1099511627776)⟩, ⟨((-1852289234251 : Rat) / 2199023255552), ((-1852289234175 : Rat) / 2199023255552)⟩, ⟨((1245287242951 : Rat) / 1099511627776), ((1245287242953 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G024082E2AtU_exact : edge q11EdgeS002G024082E2U q11EdgeS002G024082Y = q11EdgeS002G024082E2 := by
  refine q11Edge082_exact q11EdgeS002G024082E2U q11EdgeS002G024082Y q11EdgeS002G024082E2LogArgument q11EdgeS002G024082E2AtanArgument q11EdgeS002G024082E2LogValue q11EdgeS002G024082E2AtanValue q11EdgeS002G024082E2
    q11EdgeS002G024082E2LogArgument_exact q11EdgeS002G024082E2AtanArgument_exact q11EdgeS002G024082E2LogValue_exact q11EdgeS002G024082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082E2U = N3.frac (19626376093321459201) (50322585762570245000) := rfl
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
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (19626376093321459201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19626376093321459201 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082E2LogValue.lo = N3.frac (-1852289234251) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G024082E2LogValue.hi = N3.frac (-1852289234175) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1852289234251 : Int) * (2199023255552 : Int) = (-1852289234251 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.lo) = N3.frac (-1852289234251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1852289234175 : Int) * (2199023255552 : Int) = (-1852289234175 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.hi) = N3.frac (-1852289234175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082E2AtanValue.lo = N3.frac (1245287242951) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G024082E2AtanValue.hi = N3.frac (1245287242953) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1852289234251 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4051312489803 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4051312489803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19626376093321459201 : Int) * (-4051312489803 : Int) * (110660536371401944666986250240000 : Int) = (-79512582596444237155652393027403 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.lo) - (1 : Rat))) = N3.frac (-79512582596444237155652393027403) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (1245287242951 : Int) * (172907088080315538542166016 : Int) = (35790077857698223800046875 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082E2AtanValue.lo) = N3.frac (35790077857698223800046875) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-79512582596444237155652393027403 : Int) * 172907088080315538542166016 + (35790077857698223800046875 : Int) * 110660536371401944666986250240000) * (110660536371401944666986250240000 : Int) = (-56606932767517373923622393027403 : Int) * 110660536371401944666986250240000 * 172907088080315538542166016 := rfl
  have hBridge57 : ((q11EdgeS002G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E2AtanValue.lo)) = N3.frac (-56606932767517373923622393027403) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1852289234175 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4051312489727 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4051312489727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19626376093321459201 : Int) * (-4051312489727 : Int) * (110660536371401944666986250240000 : Int) = (-79512582594952632572559962128127 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.hi) - (1 : Rat))) = N3.frac (-79512582594952632572559962128127) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (1245287242953 : Int) * (172907088080315538542166016 : Int) = (35790077857755704639203125 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082E2AtanValue.hi) = N3.frac (35790077857755704639203125) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-79512582594952632572559962128127 : Int) * 172907088080315538542166016 + (35790077857755704639203125 : Int) * 110660536371401944666986250240000) * (110660536371401944666986250240000 : Int) = (-56606932765988981603469962128127 : Int) * 110660536371401944666986250240000 * 172907088080315538542166016 := rfl
  have hBridge77 : ((q11EdgeS002G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E2AtanValue.hi)) = N3.frac (-56606932765988981603469962128127) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110660536371401944666986250240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-562440620944 : Int) * 110660536371401944666986250240000 ≤ (-56606932767517373923622393027403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107785981185962626171463922614272 rfl
  have hInt80 : (-56606932767517373923622393027403 : Int) * 1099511627776 < ((-562440620944 : Int)+1) * 110660536371401944666986250240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2874555185439318495522327625727 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E2AtanValue.lo))) = N3.frac (-562440620944) 1099511627776 := root129_rdn_cert (-562440620944 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110660536371401944666986250240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-562440620927 : Int)-1) * 110660536371401944666986250240000 < (-56606932765988981603469962128127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17702527054668138005998178664447 rfl
  have hInt84 : (-56606932765988981603469962128127 : Int) * 1099511627776 ≤ (-562440620927 : Int) * 110660536371401944666986250240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92958009316733806660988071575552 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E2AtanValue.hi))) = N3.frac (-562440620927) 1099511627776 := root129_rup_cert (-562440620927 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082E2.g.lo = N3.frac (-35152538809) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-562440620944 : Int) * 68719476736 = (-35152538809 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E2AtanValue.lo))) = q11EdgeS002G024082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082E2.g.hi = N3.frac (-562440620927) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-562440620927 : Int) * 1099511627776 = (-562440620927 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082E2AtanValue.hi))) = q11EdgeS002G024082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082E2.l.lo = N3.frac (-1852289234251) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1852289234251 : Int) * 2199023255552 = (-1852289234251 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.lo) = q11EdgeS002G024082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082E2.l.hi = N3.frac (-1852289234175) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1852289234175 : Int) * 2199023255552 = (-1852289234175 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082E2LogValue.hi) = q11EdgeS002G024082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082E2.a.lo = N3.frac (1245287242951) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1245287242951 : Int) * 1099511627776 = (1245287242951 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G024082E2AtanValue.lo = q11EdgeS002G024082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082E2.a.hi = N3.frac (1245287242953) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1245287242953 : Int) * 1099511627776 = (1245287242953 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G024082E2AtanValue.hi = q11EdgeS002G024082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082E2_exact : edge (q11EdgeS002G024082X - 2) q11EdgeS002G024082Y = q11EdgeS002G024082E2 := by
  rw [q11EdgeS002G024082E2U_exact]
  exact q11EdgeS002G024082E2AtU_exact

end Li2Lean.P0.Q11Data
end
