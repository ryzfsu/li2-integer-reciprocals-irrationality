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
def q11EdgeS002G024082F00U : Rat := ((145432840499747071701 : Rat) / 50322585762570245000)
def q11EdgeS002G024082F00LogArgument : Rat := ((21235294695699603178292257353724435033401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082F00AtanArgument : Rat := ((48477613499915690567 : Rat) / 3065644755000000000)
theorem q11EdgeS002G024082F00U_exact : q11EdgeS002G024082X + frequencyEdge 0 = q11EdgeS002G024082F00U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 2 + (1 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (145432840499747071701 : Int) * 50322585762570245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G024082X + frequencyEdge 0) = N3.frac (145432840499747071701) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082F00U = N3.frac (145432840499747071701) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (145432840499747071701 : Int) * 50322585762570245000 = (145432840499747071701 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X + frequencyEdge 0) = q11EdgeS002G024082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082F00LogArgument_exact : q11EdgeS002G024082F00U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082F00LogArgument := by
  have hBridge1 : q11EdgeS002G024082F00U = N3.frac (145432840499747071701) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (145432840499747071701 : Int) * (145432840499747071701 : Int) * (2532362637831237526480028559360025000000 : Int) = (21150711095824872088067257353724435033401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082F00U * q11EdgeS002G024082F00U) = N3.frac (21150711095824872088067257353724435033401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00U ^ 2) = (q11EdgeS002G024082F00U * q11EdgeS002G024082F00U) := pow_two q11EdgeS002G024082F00U
  have hBridge8 : (q11EdgeS002G024082F00U ^ 2) = N3.frac (21150711095824872088067257353724435033401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((21150711095824872088067257353724435033401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (21235294695699603178292257353724435033401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082F00U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (21235294695699603178292257353724435033401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082F00LogArgument = N3.frac (21235294695699603178292257353724435033401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21235294695699603178292257353724435033401 : Int) * 2532362637831237526480028559360025000000 = (21235294695699603178292257353724435033401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082F00U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082F00AtanArgument_exact : q11EdgeS002G024082F00U / q11EdgeS002G024082Y = q11EdgeS002G024082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G024082F00U = N3.frac (145432840499747071701) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (145432840499747071701 : Int) * 10064517152514049 * (3065644755000000000 : Int) = (48477613499915690567 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082F00U / q11EdgeS002G024082Y) = N3.frac (48477613499915690567) (3065644755000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082F00AtanArgument = N3.frac (48477613499915690567) (3065644755000000000) := rfl
  have hInt10 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48477613499915690567 : Int) * 3065644755000000000 = (48477613499915690567 : Int) * 3065644755000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082F00U / q11EdgeS002G024082Y) = q11EdgeS002G024082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082F00LogK : Int := 3
def q11EdgeS002G024082F00LogDown : Rat := ((1152503451143 : Rat) / 1099511627776)
def q11EdgeS002G024082F00LogUp : Rat := ((144062931393 : Rat) / 137438953472)
def q11EdgeS002G024082F00LogY : Rat := ((52991823367 : Rat) / 2252015078919)
theorem q11EdgeS002G024082F00LogK_exact : logRed q11EdgeS002G024082F00LogArgument = q11EdgeS002G024082F00LogK := by
  have hBridge1 : q11EdgeS002G024082F00LogArgument = N3.frac (21235294695699603178292257353724435033401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1224912779755219753887273582849948473399 : Int) * 21235294695699603178292257353724435033401 + (10271587278237254102222610673785465086941 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082F00LogArgument.num = (21235294695699603178292257353724435033401 : Int) ∧ q11EdgeS002G024082F00LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (-1224912779755219753887273582849948473399) (10271587278237254102222610673785465086941) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 21235294695699603178292257353724435033401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (21235294695699603178292257353724435033401 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 21235294695699603178292257353724435033401 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20258901102649900211840228474880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21235294695699603178292257353724435033401 : Int) * 1 * (20258901102649900211840228474880200000000 : Int) = (21235294695699603178292257353724435033401 : Int) * 2532362637831237526480028559360025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082F00LogArgument / pow2z (3 : Int)) = N3.frac (21235294695699603178292257353724435033401) (20258901102649900211840228474880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20258901102649900211840228474880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20258901102649900211840228474880199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (21235294695699603178292257353724435033401 : Int) * 3 ≤ (4 : Int) * 20258901102649900211840228474880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17329720323500791312484141838347494899797 rfl
  have hBridge42 : (q11EdgeS002G024082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (20258901102649900211840228474880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20258901102649900211840228474880199999999 rfl
  have hInt45 : (2 : Int) * 20258901102649900211840228474880200000000 ≤ (21235294695699603178292257353724435033401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23188081881799009111196315111412905100203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G024082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21235294695699603178292257353724435033401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G024082F00LogDown_exact : rdn (q11EdgeS002G024082F00LogArgument / pow2z q11EdgeS002G024082F00LogK) = q11EdgeS002G024082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G024082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F00LogArgument = N3.frac (21235294695699603178292257353724435033401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20258901102649900211840228474880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21235294695699603178292257353724435033401 : Int) * 1 * (20258901102649900211840228474880200000000 : Int) = (21235294695699603178292257353724435033401 : Int) * 2532362637831237526480028559360025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F00LogArgument / pow2z q11EdgeS002G024082F00LogK) = N3.frac (21235294695699603178292257353724435033401) (20258901102649900211840228474880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20258901102649900211840228474880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1152503451143 : Int) * 20258901102649900211840228474880200000000 ≤ (21235294695699603178292257353724435033401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2991181050952922630009796242625839346176 rfl
  have hInt18 : (21235294695699603178292257353724435033401 : Int) * 1099511627776 < ((1152503451143 : Int)+1) * 20258901102649900211840228474880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17267720051696977581830432232254360653823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082F00LogArgument / pow2z q11EdgeS002G024082F00LogK)) = N3.frac (1152503451143) 1099511627776 := root129_rdn_cert (1152503451143 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082F00LogDown = N3.frac (1152503451143) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152503451143 : Int) * 1099511627776 = (1152503451143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082F00LogArgument / pow2z q11EdgeS002G024082F00LogK)) = q11EdgeS002G024082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082F00LogUp_exact : rup (q11EdgeS002G024082F00LogArgument / pow2z q11EdgeS002G024082F00LogK) = q11EdgeS002G024082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G024082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G024082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F00LogArgument = N3.frac (21235294695699603178292257353724435033401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20258901102649900211840228474880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21235294695699603178292257353724435033401 : Int) * 1 * (20258901102649900211840228474880200000000 : Int) = (21235294695699603178292257353724435033401 : Int) * 2532362637831237526480028559360025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F00LogArgument / pow2z q11EdgeS002G024082F00LogK) = N3.frac (21235294695699603178292257353724435033401) (20258901102649900211840228474880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20258901102649900211840228474880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1152503451144 : Int)-1) * 20258901102649900211840228474880200000000 < (21235294695699603178292257353724435033401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2991181050952922630009796242625839346175 rfl
  have hInt18 : (21235294695699603178292257353724435033401 : Int) * 1099511627776 ≤ (1152503451144 : Int) * 20258901102649900211840228474880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17267720051696977581830432232254360653824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082F00LogArgument / pow2z q11EdgeS002G024082F00LogK)) = N3.frac (1152503451144) 1099511627776 := root129_rup_cert (1152503451144 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082F00LogUp = N3.frac (144062931393) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152503451144 : Int) * 137438953472 = (144062931393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082F00LogArgument / pow2z q11EdgeS002G024082F00LogK)) = q11EdgeS002G024082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082F00LogY_exact : logCoordinate q11EdgeS002G024082F00LogDown = q11EdgeS002G024082F00LogY := by
  have hBridge1 : q11EdgeS002G024082F00LogDown = N3.frac (1152503451143) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1152503451143 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (52991823367 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082F00LogDown - (1 : Rat)) = N3.frac (52991823367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1152503451143 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2252015078919 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082F00LogDown + (1 : Rat)) = N3.frac (2252015078919) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52991823367 : Int) * 1099511627776 * (2252015078919 : Int) = (52991823367 : Int) * 1099511627776 * (2252015078919 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082F00LogDown - (1 : Rat)) / (q11EdgeS002G024082F00LogDown + (1 : Rat))) = N3.frac (52991823367) (2252015078919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082F00LogDown = ((q11EdgeS002G024082F00LogDown - (1 : Rat)) / (q11EdgeS002G024082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082F00LogDown = N3.frac (52991823367) (2252015078919) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt23 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52991823367 : Int) * 2252015078919 = (52991823367 : Int) * 2252015078919 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082F00LogDown = q11EdgeS002G024082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082F00LogH0 : Rat := ((61522581683268280093006098673619210057230543876145905904983963340734753270078572124380912105571008068311677141793614652762652 : Rat) / 61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685)
def q11EdgeS002G024082F00LogH1 : Rat := ((4044220698503290321840713954755237012549524142555506905068268223574263306760882816046282085270891103 : Rat) / 12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085)
def q11EdgeS002G024082F00LogH2 : Rat := ((478487943010210895237309759702545770182983671063591519865778947771574274272 : Rat) / 2391493470529848968120159792921798661316627096711772263750796461574055145485)
def q11EdgeS002G024082F00LogH3 : Rat := ((94350386361228944789363517155474777847130902498205 : Rat) / 660168270194751149229021736650422727224044578061839)
def q11EdgeS002G024082F00LogH4 : Rat := ((2067132010094736360194236 : Rat) / 18595763690821349260098057)
def q11EdgeS002G024082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082F00LogP1 : Rat := ((2808133343759327216689 : Rat) / 5071571915678549798208561)
def q11EdgeS002G024082F00LogP2 : Rat := ((7885612876332939800440111744658663560122721 : Rat) / 25720841695899395424507340388977508852884853690721)
def q11EdgeS002G024082F00LogP3 : Rat := ((22143852454008424300100474604379076445303500875444756548199290769 : Rat) / 130445098392537216442917806886643563344543296184278487113679806994948462481)
def q11EdgeS002G024082F00LogP4 : Rat := ((62182890435387860130677680191835464621993769091246778083135156872104385301508580443841 : Rat) / 661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841)
def q11EdgeS002G024082F00LogP5 : Rat := ((174617848042945598290356434155790919298359285057032543154530432862797776260383766982213403551736242802462449 : Rat) / 3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801)
def q11EdgeS002G024082F00LogP6 : Rat := ((490350201504894915032906324998320765035604485724538513754999779649470253389492119699951711172746409642707993802977127634608611361 : Rat) / 17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361)
theorem q11EdgeS002G024082F00LogH6_exact : hsum (q11EdgeS002G024082F00LogY ^ 2) 6 0 = q11EdgeS002G024082F00LogH6 := by
  have hBridge1 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt2 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge6 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge8 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082F00LogH5_exact : hsum (q11EdgeS002G024082F00LogY ^ 2) 5 1 = q11EdgeS002G024082F00LogH5 := by
  have hBridge1 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt2 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge6 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge8 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2808133343759327216689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5071571915678549798208561 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH6)) = q11EdgeS002G024082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 5 0 q11EdgeS002G024082F00LogH6 q11EdgeS002G024082F00LogH5 q11EdgeS002G024082F00LogH6_exact hBridge32
theorem q11EdgeS002G024082F00LogH4_exact : hsum (q11EdgeS002G024082F00LogY ^ 2) 4 2 = q11EdgeS002G024082F00LogH4 := by
  have hBridge1 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt2 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge6 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge8 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F00LogH4 = N3.frac (2067132010094736360194236) (18595763690821349260098057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55787291072464047780294171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2808133343759327216689 : Int) * (1 : Int) * (55787291072464047780294171 : Int) = (2808133343759327216689 : Int) * 5071571915678549798208561 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH5) = N3.frac (2808133343759327216689) (55787291072464047780294171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55787291072464047780294171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18595763690821349260098057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55787291072464047780294171 + (2808133343759327216689 : Int) * 9) * (18595763690821349260098057 : Int) = (2067132010094736360194236 : Int) * 9 * 55787291072464047780294171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH5)) = N3.frac (2067132010094736360194236) (18595763690821349260098057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18595763690821349260098057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18595763690821349260098057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2067132010094736360194236 : Int) * 18595763690821349260098057 = (2067132010094736360194236 : Int) * 18595763690821349260098057 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH5)) = q11EdgeS002G024082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 4 1 q11EdgeS002G024082F00LogH5 q11EdgeS002G024082F00LogH4 q11EdgeS002G024082F00LogH5_exact hBridge32
theorem q11EdgeS002G024082F00LogH3_exact : hsum (q11EdgeS002G024082F00LogY ^ 2) 3 3 = q11EdgeS002G024082F00LogH3 := by
  have hBridge1 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt2 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge6 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge8 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F00LogH3 = N3.frac (94350386361228944789363517155474777847130902498205) (660168270194751149229021736650422727224044578061839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F00LogH4 = N3.frac (2067132010094736360194236) (18595763690821349260098057) := rfl
  have hInt19 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18595763690821349260098057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94309752884964449889860248092917532460577796865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2808133343759327216689 : Int) * (2067132010094736360194236 : Int) * (94309752884964449889860248092917532460577796865977 : Int) = (5804782323499271357609866079606483793300804604 : Int) * 5071571915678549798208561 * 18595763690821349260098057 := rfl
  have hBridge23 : ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH4) = N3.frac (5804782323499271357609866079606483793300804604) (94309752884964449889860248092917532460577796865977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94309752884964449889860248092917532460577796865977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (660168270194751149229021736650422727224044578061839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94309752884964449889860248092917532460577796865977 + (5804782323499271357609866079606483793300804604 : Int) * 7) * (660168270194751149229021736650422727224044578061839 : Int) = (94350386361228944789363517155474777847130902498205 : Int) * 7 * 94309752884964449889860248092917532460577796865977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH4)) = N3.frac (94350386361228944789363517155474777847130902498205) (660168270194751149229021736650422727224044578061839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (660168270194751149229021736650422727224044578061839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (660168270194751149229021736650422727224044578061839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94350386361228944789363517155474777847130902498205 : Int) * 660168270194751149229021736650422727224044578061839 = (94350386361228944789363517155474777847130902498205 : Int) * 660168270194751149229021736650422727224044578061839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH4)) = q11EdgeS002G024082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 3 2 q11EdgeS002G024082F00LogH4 q11EdgeS002G024082F00LogH3 q11EdgeS002G024082F00LogH4_exact hBridge32
theorem q11EdgeS002G024082F00LogH2_exact : hsum (q11EdgeS002G024082F00LogY ^ 2) 2 4 = q11EdgeS002G024082F00LogH2 := by
  have hBridge1 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt2 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge6 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge8 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F00LogH2 = N3.frac (478487943010210895237309759702545770182983671063591519865778947771574274272) (2391493470529848968120159792921798661316627096711772263750796461574055145485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F00LogH3 = N3.frac (94350386361228944789363517155474777847130902498205) (660168270194751149229021736650422727224044578061839) := rfl
  have hInt19 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (660168270194751149229021736650422727224044578061839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (478298694105969793624031958584359732263325419342354452750159292314811029097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2808133343759327216689 : Int) * (94350386361228944789363517155474777847130902498205 : Int) * (478298694105969793624031958584359732263325419342354452750159292314811029097 : Int) = (37849780848220322655560223637207583931650344247413423123931091352649035 : Int) * 5071571915678549798208561 * 660168270194751149229021736650422727224044578061839 := rfl
  have hBridge23 : ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH3) = N3.frac (37849780848220322655560223637207583931650344247413423123931091352649035) (478298694105969793624031958584359732263325419342354452750159292314811029097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (478298694105969793624031958584359732263325419342354452750159292314811029097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2391493470529848968120159792921798661316627096711772263750796461574055145485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 478298694105969793624031958584359732263325419342354452750159292314811029097 + (37849780848220322655560223637207583931650344247413423123931091352649035 : Int) * 5) * (2391493470529848968120159792921798661316627096711772263750796461574055145485 : Int) = (478487943010210895237309759702545770182983671063591519865778947771574274272 : Int) * 5 * 478298694105969793624031958584359732263325419342354452750159292314811029097 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH3)) = N3.frac (478487943010210895237309759702545770182983671063591519865778947771574274272) (2391493470529848968120159792921798661316627096711772263750796461574055145485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2391493470529848968120159792921798661316627096711772263750796461574055145485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2391493470529848968120159792921798661316627096711772263750796461574055145485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (478487943010210895237309759702545770182983671063591519865778947771574274272 : Int) * 2391493470529848968120159792921798661316627096711772263750796461574055145485 = (478487943010210895237309759702545770182983671063591519865778947771574274272 : Int) * 2391493470529848968120159792921798661316627096711772263750796461574055145485 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH3)) = q11EdgeS002G024082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 2 3 q11EdgeS002G024082F00LogH3 q11EdgeS002G024082F00LogH2 q11EdgeS002G024082F00LogH3_exact hBridge32
theorem q11EdgeS002G024082F00LogH1_exact : hsum (q11EdgeS002G024082F00LogY ^ 2) 1 5 = q11EdgeS002G024082F00LogH1 := by
  have hBridge1 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt2 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge6 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge8 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F00LogH1 = N3.frac (4044220698503290321840713954755237012549524142555506905068268223574263306760882816046282085270891103) (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F00LogH2 = N3.frac (478487943010210895237309759702545770182983671063591519865778947771574274272) (2391493470529848968120159792921798661316627096711772263750796461574055145485) := rfl
  have hInt19 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2391493470529848968120159792921798661316627096711772263750796461574055145485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2808133343759327216689 : Int) * (478487943010210895237309759702545770182983671063591519865778947771574274272 : Int) * (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 : Int) = (1343657947353785922362957725227485925217521150158890457445393205008518446454550843930792861725408 : Int) * 5071571915678549798208561 * 2391493470529848968120159792921798661316627096711772263750796461574055145485 := rfl
  have hBridge23 : ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH2) = N3.frac (1343657947353785922362957725227485925217521150158890457445393205008518446454550843930792861725408) (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 + (1343657947353785922362957725227485925217521150158890457445393205008518446454550843930792861725408 : Int) * 3) * (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 : Int) = (4044220698503290321840713954755237012549524142555506905068268223574263306760882816046282085270891103 : Int) * 3 * 12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH2)) = N3.frac (4044220698503290321840713954755237012549524142555506905068268223574263306760882816046282085270891103) (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4044220698503290321840713954755237012549524142555506905068268223574263306760882816046282085270891103 : Int) * 12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 = (4044220698503290321840713954755237012549524142555506905068268223574263306760882816046282085270891103 : Int) * 12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH2)) = q11EdgeS002G024082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 1 4 q11EdgeS002G024082F00LogH2 q11EdgeS002G024082F00LogH1 q11EdgeS002G024082F00LogH2_exact hBridge32
theorem q11EdgeS002G024082F00LogH0_exact : hsum (q11EdgeS002G024082F00LogY ^ 2) 0 6 = q11EdgeS002G024082F00LogH0 := by
  have hBridge1 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt2 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge6 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge8 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F00LogH0 = N3.frac (61522581683268280093006098673619210057230543876145905904983963340734753270078572124380912105571008068311677141793614652762652) (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F00LogH1 = N3.frac (4044220698503290321840713954755237012549524142555506905068268223574263306760882816046282085270891103) (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085) := rfl
  have hInt19 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2808133343759327216689 : Int) * (4044220698503290321840713954755237012549524142555506905068268223574263306760882816046282085270891103 : Int) * (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 : Int) = (11356710992988726594640656859465394813272924180479349699327022007801276086116620095871662699601670256871656032831803217967 : Int) * 5071571915678549798208561 * 12128631121667809607755052991090028579872919864216044043832468491107764364943284795607053877227497085 := rfl
  have hBridge23 : ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH1) = N3.frac (11356710992988726594640656859465394813272924180479349699327022007801276086116620095871662699601670256871656032831803217967) (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 + (11356710992988726594640656859465394813272924180479349699327022007801276086116620095871662699601670256871656032831803217967 : Int) * 1) * (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 : Int) = (61522581683268280093006098673619210057230543876145905904983963340734753270078572124380912105571008068311677141793614652762652 : Int) * 1 * 61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH1)) = N3.frac (61522581683268280093006098673619210057230543876145905904983963340734753270078572124380912105571008068311677141793614652762652) (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61522581683268280093006098673619210057230543876145905904983963340734753270078572124380912105571008068311677141793614652762652 : Int) * 61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 = (61522581683268280093006098673619210057230543876145905904983963340734753270078572124380912105571008068311677141793614652762652 : Int) * 61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082F00LogY ^ 2) * q11EdgeS002G024082F00LogH1)) = q11EdgeS002G024082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 0 5 q11EdgeS002G024082F00LogH1 q11EdgeS002G024082F00LogH0 q11EdgeS002G024082F00LogH1_exact hBridge32
theorem q11EdgeS002G024082F00LogP0_exact : (q11EdgeS002G024082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082F00LogP0 := by
  have hBridge1 : q11EdgeS002G024082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082F00LogP1_exact : (q11EdgeS002G024082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082F00LogP1 := by
  have hBridge1 : q11EdgeS002G024082F00LogP1 = N3.frac (2808133343759327216689) (5071571915678549798208561) := rfl
  have hBridge2 : q11EdgeS002G024082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt4 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge8 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge10 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2808133343759327216689 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 1 * 5071571915678549798208561 := rfl
  have hBridge15 : (q11EdgeS002G024082F00LogP0 * (q11EdgeS002G024082F00LogY ^ 2)) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2808133343759327216689 : Int) * 5071571915678549798208561 = (2808133343759327216689 : Int) * 5071571915678549798208561 := rfl
  have hBridge19 : (q11EdgeS002G024082F00LogP0 * (q11EdgeS002G024082F00LogY ^ 2)) = q11EdgeS002G024082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 0 q11EdgeS002G024082F00LogP0 q11EdgeS002G024082F00LogP1 q11EdgeS002G024082F00LogP0_exact hBridge19
theorem q11EdgeS002G024082F00LogP2_exact : (q11EdgeS002G024082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082F00LogP2 := by
  have hBridge1 : q11EdgeS002G024082F00LogP2 = N3.frac (7885612876332939800440111744658663560122721) (25720841695899395424507340388977508852884853690721) := rfl
  have hBridge2 : q11EdgeS002G024082F00LogP1 = N3.frac (2808133343759327216689) (5071571915678549798208561) := rfl
  have hBridge3 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt4 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge8 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge10 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge9.trans hBridge8
  have hInt11 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25720841695899395424507340388977508852884853690721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2808133343759327216689 : Int) * (2808133343759327216689 : Int) * (25720841695899395424507340388977508852884853690721 : Int) = (7885612876332939800440111744658663560122721 : Int) * 5071571915678549798208561 * 5071571915678549798208561 := rfl
  have hBridge15 : (q11EdgeS002G024082F00LogP1 * (q11EdgeS002G024082F00LogY ^ 2)) = N3.frac (7885612876332939800440111744658663560122721) (25720841695899395424507340388977508852884853690721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25720841695899395424507340388977508852884853690721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25720841695899395424507340388977508852884853690721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7885612876332939800440111744658663560122721 : Int) * 25720841695899395424507340388977508852884853690721 = (7885612876332939800440111744658663560122721 : Int) * 25720841695899395424507340388977508852884853690721 := rfl
  have hBridge19 : (q11EdgeS002G024082F00LogP1 * (q11EdgeS002G024082F00LogY ^ 2)) = q11EdgeS002G024082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 1 q11EdgeS002G024082F00LogP1 q11EdgeS002G024082F00LogP2 q11EdgeS002G024082F00LogP1_exact hBridge19
theorem q11EdgeS002G024082F00LogP3_exact : (q11EdgeS002G024082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082F00LogP3 := by
  have hBridge1 : q11EdgeS002G024082F00LogP3 = N3.frac (22143852454008424300100474604379076445303500875444756548199290769) (130445098392537216442917806886643563344543296184278487113679806994948462481) := rfl
  have hBridge2 : q11EdgeS002G024082F00LogP2 = N3.frac (7885612876332939800440111744658663560122721) (25720841695899395424507340388977508852884853690721) := rfl
  have hBridge3 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt4 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge8 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge10 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge9.trans hBridge8
  have hInt11 : (25720841695899395424507340388977508852884853690721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130445098392537216442917806886643563344543296184278487113679806994948462481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7885612876332939800440111744658663560122721 : Int) * (2808133343759327216689 : Int) * (130445098392537216442917806886643563344543296184278487113679806994948462481 : Int) = (22143852454008424300100474604379076445303500875444756548199290769 : Int) * 25720841695899395424507340388977508852884853690721 * 5071571915678549798208561 := rfl
  have hBridge15 : (q11EdgeS002G024082F00LogP2 * (q11EdgeS002G024082F00LogY ^ 2)) = N3.frac (22143852454008424300100474604379076445303500875444756548199290769) (130445098392537216442917806886643563344543296184278487113679806994948462481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130445098392537216442917806886643563344543296184278487113679806994948462481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130445098392537216442917806886643563344543296184278487113679806994948462481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22143852454008424300100474604379076445303500875444756548199290769 : Int) * 130445098392537216442917806886643563344543296184278487113679806994948462481 = (22143852454008424300100474604379076445303500875444756548199290769 : Int) * 130445098392537216442917806886643563344543296184278487113679806994948462481 := rfl
  have hBridge19 : (q11EdgeS002G024082F00LogP2 * (q11EdgeS002G024082F00LogY ^ 2)) = q11EdgeS002G024082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 2 q11EdgeS002G024082F00LogP2 q11EdgeS002G024082F00LogP3 q11EdgeS002G024082F00LogP2_exact hBridge19
theorem q11EdgeS002G024082F00LogP4_exact : (q11EdgeS002G024082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082F00LogP4 := by
  have hBridge1 : q11EdgeS002G024082F00LogP4 = N3.frac (62182890435387860130677680191835464621993769091246778083135156872104385301508580443841) (661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841) := rfl
  have hBridge2 : q11EdgeS002G024082F00LogP3 = N3.frac (22143852454008424300100474604379076445303500875444756548199290769) (130445098392537216442917806886643563344543296184278487113679806994948462481) := rfl
  have hBridge3 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt4 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge8 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge10 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge9.trans hBridge8
  have hInt11 : (130445098392537216442917806886643563344543296184278487113679806994948462481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22143852454008424300100474604379076445303500875444756548199290769 : Int) * (2808133343759327216689 : Int) * (661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841 : Int) = (62182890435387860130677680191835464621993769091246778083135156872104385301508580443841 : Int) * 130445098392537216442917806886643563344543296184278487113679806994948462481 * 5071571915678549798208561 := rfl
  have hBridge15 : (q11EdgeS002G024082F00LogP3 * (q11EdgeS002G024082F00LogY ^ 2)) = N3.frac (62182890435387860130677680191835464621993769091246778083135156872104385301508580443841) (661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62182890435387860130677680191835464621993769091246778083135156872104385301508580443841 : Int) * 661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841 = (62182890435387860130677680191835464621993769091246778083135156872104385301508580443841 : Int) * 661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841 := rfl
  have hBridge19 : (q11EdgeS002G024082F00LogP3 * (q11EdgeS002G024082F00LogY ^ 2)) = q11EdgeS002G024082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 3 q11EdgeS002G024082F00LogP3 q11EdgeS002G024082F00LogP4 q11EdgeS002G024082F00LogP3_exact hBridge19
theorem q11EdgeS002G024082F00LogP5_exact : (q11EdgeS002G024082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082F00LogP5 := by
  have hBridge1 : q11EdgeS002G024082F00LogP5 = N3.frac (174617848042945598290356434155790919298359285057032543154530432862797776260383766982213403551736242802462449) (3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801) := rfl
  have hBridge2 : q11EdgeS002G024082F00LogP4 = N3.frac (62182890435387860130677680191835464621993769091246778083135156872104385301508580443841) (661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841) := rfl
  have hBridge3 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt4 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge8 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge10 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge9.trans hBridge8
  have hInt11 : (661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62182890435387860130677680191835464621993769091246778083135156872104385301508580443841 : Int) * (2808133343759327216689 : Int) * (3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801 : Int) = (174617848042945598290356434155790919298359285057032543154530432862797776260383766982213403551736242802462449 : Int) * 661561697545516887695730163150365195265795628957238766027225554060423510815088261578566575121499841 * 5071571915678549798208561 := rfl
  have hBridge15 : (q11EdgeS002G024082F00LogP4 * (q11EdgeS002G024082F00LogY ^ 2)) = N3.frac (174617848042945598290356434155790919298359285057032543154530432862797776260383766982213403551736242802462449) (3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174617848042945598290356434155790919298359285057032543154530432862797776260383766982213403551736242802462449 : Int) * 3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801 = (174617848042945598290356434155790919298359285057032543154530432862797776260383766982213403551736242802462449 : Int) * 3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801 := rfl
  have hBridge19 : (q11EdgeS002G024082F00LogP4 * (q11EdgeS002G024082F00LogY ^ 2)) = q11EdgeS002G024082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 4 q11EdgeS002G024082F00LogP4 q11EdgeS002G024082F00LogP5 q11EdgeS002G024082F00LogP4_exact hBridge19
theorem q11EdgeS002G024082F00LogP6_exact : (q11EdgeS002G024082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082F00LogP6 := by
  have hBridge1 : q11EdgeS002G024082F00LogP6 = N3.frac (490350201504894915032906324998320765035604485724538513754999779649470253389492119699951711172746409642707993802977127634608611361) (17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361) := rfl
  have hBridge2 : q11EdgeS002G024082F00LogP5 = N3.frac (174617848042945598290356434155790919298359285057032543154530432862797776260383766982213403551736242802462449) (3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801) := rfl
  have hBridge3 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hInt4 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge8 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge10 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge9.trans hBridge8
  have hInt11 : (3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174617848042945598290356434155790919298359285057032543154530432862797776260383766982213403551736242802462449 : Int) * (2808133343759327216689 : Int) * (17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361 : Int) = (490350201504894915032906324998320765035604485724538513754999779649470253389492119699951711172746409642707993802977127634608611361 : Int) * 3355157725760470438167897710005076981586396597379932357560980162839651926945043027506456751429349439893898481041497246338801 * 5071571915678549798208561 := rfl
  have hBridge15 : (q11EdgeS002G024082F00LogP5 * (q11EdgeS002G024082F00LogY ^ 2)) = N3.frac (490350201504894915032906324998320765035604485724538513754999779649470253389492119699951711172746409642707993802977127634608611361) (17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490350201504894915032906324998320765035604485724538513754999779649470253389492119699951711172746409642707993802977127634608611361 : Int) * 17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361 = (490350201504894915032906324998320765035604485724538513754999779649470253389492119699951711172746409642707993802977127634608611361 : Int) * 17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361 := rfl
  have hBridge19 : (q11EdgeS002G024082F00LogP5 * (q11EdgeS002G024082F00LogY ^ 2)) = q11EdgeS002G024082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00LogY ^ 2) 5 q11EdgeS002G024082F00LogP5 q11EdgeS002G024082F00LogP6 q11EdgeS002G024082F00LogP5_exact hBridge19
def q11EdgeS002G024082F00LogPositive : QI := ⟨((1169062294389 : Rat) / 549755813888), ((584531147195 : Rat) / 274877906944)⟩
theorem q11EdgeS002G024082F00LogPositive_exact : logPos q11EdgeS002G024082F00LogArgument q11EdgeS002G024082F00LogK = q11EdgeS002G024082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082F00LogArgument q11EdgeS002G024082F00LogK q11EdgeS002G024082F00LogDown q11EdgeS002G024082F00LogUp q11EdgeS002G024082F00LogY q11EdgeS002G024082F00LogH0 q11EdgeS002G024082F00LogP6 q11EdgeS002G024082F00LogPositive
    q11EdgeS002G024082F00LogDown_exact q11EdgeS002G024082F00LogUp_exact q11EdgeS002G024082F00LogY_exact q11EdgeS002G024082F00LogH0_exact q11EdgeS002G024082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F00LogDown = N3.frac (1152503451143) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082F00LogUp = N3.frac (144062931393) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G024082F00LogY = N3.frac (52991823367) (2252015078919) := rfl
  have hBridge7 : q11EdgeS002G024082F00LogH0 = N3.frac (61522581683268280093006098673619210057230543876145905904983963340734753270078572124380912105571008068311677141793614652762652) (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685) := rfl
  have hBridge8 : q11EdgeS002G024082F00LogP6 = N3.frac (490350201504894915032906324998320765035604485724538513754999779649470253389492119699951711172746409642707993802977127634608611361) (17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1152503451143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1152503451142 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2252015078919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2252015078918 rfl
  have hInt15 : (0 : Int) * 2252015078919 ≤ (52991823367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52991823367 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G024082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52991823367 : Int) * (61522581683268280093006098673619210057230543876145905904983963340734753270078572124380912105571008068311677141793614652762652 : Int) * (138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515 : Int) = (3260193781641582237962461512966202161970830942282067370437112470319819281286329340226763248524770916232104265001458641247661493358489284 : Int) * 2252015078919 * 61511224972275291366411458016759744662417270951965426555284636318726951993992455504285040442871406398054805485760782849544685 := rfl
  have hBridge21 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0) = N3.frac (3260193781641582237962461512966202161970830942282067370437112470319819281286329340226763248524770916232104265001458641247661493358489284) (138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3260193781641582237962461512966202161970830942282067370437112470319819281286329340226763248524770916232104265001458641247661493358489284 : Int) * (138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515 : Int) = (6520387563283164475924923025932404323941661884564134740874224940639638562572658680453526497049541832464208530002917282495322986716978568 : Int) * 1 * 138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0)) = N3.frac (6520387563283164475924923025932404323941661884564134740874224940639638562572658680453526497049541832464208530002917282495322986716978568) (138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38320116742061488919542081134670859125529694068621415955321676891610767472446901192549158123785248414586809609613863410162653184107808448646423706456636729814759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52991823367 : Int) * (490350201504894915032906324998320765035604485724538513754999779649470253389492119699951711172746409642707993802977127634608611361 : Int) * (38320116742061488919542081134670859125529694068621415955321676891610767472446901192549158123785248414586809609613863410162653184107808448646423706456636729814759 : Int) = (25984551266120248923320244966968110552375062373587617938493648236308648842736699460978262116895578164069807587166294546354194049419261472487 : Int) * 2252015078919 * 17015923694638715489172715743300690883489883608449895520262685784952528295672240471929188890662624517324771516557491888358625873599160365305864675361 := rfl
  have hBridge31 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) = N3.frac (25984551266120248923320244966968110552375062373587617938493648236308648842736699460978262116895578164069807587166294546354194049419261472487) (38320116742061488919542081134670859125529694068621415955321676891610767472446901192549158123785248414586809609613863410162653184107808448646423706456636729814759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2252015078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (52991823367 : Int) * (52991823367 : Int) * (5071571915678549798208561 : Int) = (2808133343759327216689 : Int) * 2252015078919 * 2252015078919 := rfl
  have hBridge36 : (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) = N3.frac (2808133343759327216689) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G024082F00LogY ^ 2) = (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogY) := pow_two q11EdgeS002G024082F00LogY
  have hBridge38 : (q11EdgeS002G024082F00LogY ^ 2) = N3.frac (2808133343759327216689) (5071571915678549798208561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5071571915678549798208561 - (2808133343759327216689 : Int) * 1) * (5071571915678549798208561 : Int) = (5068763782334790470991872 : Int) * 1 * 5071571915678549798208561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2)) = N3.frac (5068763782334790470991872) (5071571915678549798208561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38320116742061488919542081134670859125529694068621415955321676891610767472446901192549158123785248414586809609613863410162653184107808448646423706456636729814759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5071571915678549798208561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38298898863394035277037255515343231947829538999116057195470965047124721339457473866272526055333200192022377540685038587694700620602056490318683717474125525024768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5068763782334790470991872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (25984551266120248923320244966968110552375062373587617938493648236308648842736699460978262116895578164069807587166294546354194049419261472487 : Int) * 5071571915678549798208561 * (38298898863394035277037255515343231947829538999116057195470965047124721339457473866272526055333200192022377540685038587694700620602056490318683717474125525024768 : Int) = (25984551266120248923320244966968110552375062373587617938493648236308648842736699460978262116895578164069807587166294546354194049419261472487 : Int) * 38320116742061488919542081134670859125529694068621415955321676891610767472446901192549158123785248414586809609613863410162653184107808448646423706456636729814759 * (5068763782334790470991872 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2))) = N3.frac (25984551266120248923320244966968110552375062373587617938493648236308648842736699460978262116895578164069807587166294546354194049419261472487) (38298898863394035277037255515343231947829538999116057195470965047124721339457473866272526055333200192022377540685038587694700620602056490318683717474125525024768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38298898863394035277037255515343231947829538999116057195470965047124721339457473866272526055333200192022377540685038587694700620602056490318683717474125525024768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19149449431697017638518627757671615973914769499558028597735482523562360669728736933136263027666600096011188770342519293847350310301028245159341858737062762512384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (25984551266120248923320244966968110552375062373587617938493648236308648842736699460978262116895578164069807587166294546354194049419261472487 : Int) * (19149449431697017638518627757671615973914769499558028597735482523562360669728736933136263027666600096011188770342519293847350310301028245159341858737062762512384 : Int) = (25984551266120248923320244966968110552375062373587617938493648236308648842736699460978262116895578164069807587166294546354194049419261472487 : Int) * 1 * 38298898863394035277037255515343231947829538999116057195470965047124721339457473866272526055333200192022377540685038587694700620602056490318683717474125525024768 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2)))) = N3.frac (25984551266120248923320244966968110552375062373587617938493648236308648842736699460978262116895578164069807587166294546354194049419261472487) (19149449431697017638518627757671615973914769499558028597735482523562360669728736933136263027666600096011188770342519293847350310301028245159341858737062762512384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G024082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G024082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G024082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G024082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((144062931393 : Int) * 1099511627776 - (1152503451143 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G024082F00LogUp - q11EdgeS002G024082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1152503451143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1152503451143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1152503451143 : Int) = (1 : Int) * 1099511627776 * (1152503451143 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G024082F00LogUp - q11EdgeS002G024082F00LogDown) / q11EdgeS002G024082F00LogDown) = N3.frac (1) (1152503451143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19149449431697017638518627757671615973914769499558028597735482523562360669728736933136263027666600096011188770342519293847350310301028245159341858737062762512384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6520387563283164475924923025932404323941661884564134740874224940639638562572658680453526497049541832464208530002917282495322986716978568 : Int) * 19149449431697017638518627757671615973914769499558028597735482523562360669728736933136263027666600096011188770342519293847350310301028245159341858737062762512384 - (25984551266120248923320244966968110552375062373587617938493648236308648842736699460978262116895578164069807587166294546354194049419261472487 : Int) * 138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515) * (8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720 : Int) = (409714516457304554483375319872445656237408504247931495292997321254678859102358659870851740173178337764331723400144046258998611769203836069383707530118392630679 : Int) * 138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515 * 19149449431697017638518627757671615973914769499558028597735482523562360669728736933136263027666600096011188770342519293847350310301028245159341858737062762512384 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2))))) = N3.frac (409714516457304554483375319872445656237408504247931495292997321254678859102358659870851740173178337764331723400144046258998611769203836069383707530118392630679) (8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G024082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((409714516457304554483375319872445656237408504247931495292997321254678859102358659870851740173178337764331723400144046258998611769203836069383707530118392630679 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720) * (830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000 : Int) = (1765230897763606606964722909658954421419285017023422146750904000972248563274431717488126255855639682121484881840802650458498727506205698301644074098930937091598224389925737447 : Int) * 8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2))))) + ((q11EdgeS002G024082F00LogK : Rat) * L2.lo)) = N3.frac (1765230897763606606964722909658954421419285017023422146750904000972248563274431717488126255855639682121484881840802650458498727506205698301644074098930937091598224389925737447) (830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19149449431697017638518627757671615973914769499558028597735482523562360669728736933136263027666600096011188770342519293847350310301028245159341858737062762512384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (95747247158485088192593138788358079869573847497790142988677412617811803348643684665681315138333000480055943851712596469236751551505141225796709293685313812561920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6520387563283164475924923025932404323941661884564134740874224940639638562572658680453526497049541832464208530002917282495322986716978568 : Int) * 19149449431697017638518627757671615973914769499558028597735482523562360669728736933136263027666600096011188770342519293847350310301028245159341858737062762512384 + (25984551266120248923320244966968110552375062373587617938493648236308648842736699460978262116895578164069807587166294546354194049419261472487 : Int) * 138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515) * (95747247158485088192593138788358079869573847497790142988677412617811803348643684665681315138333000480055943851712596469236751551505141225796709293685313812561920 : Int) = (4506859681030350099576974031258104707844695996396927553746721157537343629510881740942455630332328710017431578570540290489682805332905142226762723325494933662339 : Int) * 138524206160342903873522818971439051600595919456199026342058828575826090432363244096373071295624156990483914304102763519672595493491995515 * 19149449431697017638518627757671615973914769499558028597735482523562360669728736933136263027666600096011188770342519293847350310301028245159341858737062762512384 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2))))) = N3.frac (4506859681030350099576974031258104707844695996396927553746721157537343629510881740942455630332328710017431578570540290489682805332905142226762723325494933662339) (95747247158485088192593138788358079869573847497790142988677412617811803348643684665681315138333000480055943851712596469236751551505141225796709293685313812561920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (95747247158485088192593138788358079869573847497790142988677412617811803348643684665681315138333000480055943851712596469236751551505141225796709293685313812561920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1152503451143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4506859681030350099576974031258104707844695996396927553746721157537343629510881740942455630332328710017431578570540290489682805332905142226762723325494933662339 : Int) * 1152503451143 + (1 : Int) * 95747247158485088192593138788358079869573847497790142988677412617811803348643684665681315138333000480055943851712596469236751551505141225796709293685313812561920) * (8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720 : Int) = (409714516464857065683943267292702466183307923259813821131333763752346118661909494889075035326752949398511509696091170439150409730728328952993050186770158006889 : Int) * 95747247158485088192593138788358079869573847497790142988677412617811803348643684665681315138333000480055943851712596469236751551505141225796709293685313812561920 * 1152503451143 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2))))) + ((q11EdgeS002G024082F00LogUp - q11EdgeS002G024082F00LogDown) / q11EdgeS002G024082F00LogDown)) = N3.frac (409714516464857065683943267292702466183307923259813821131333763752346118661909494889075035326752949398511509696091170439150409730728328952993050186770158006889) (8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G024082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((409714516464857065683943267292702466183307923259813821131333763752346118661909494889075035326752949398511509696091170439150409730728328952993050186770158006889 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720) * (830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000 : Int) = (1765230897764326870562848446864548919221175589879074867668956175019958897741201988642476984469191877774299413987867010014365988604997230047618987816354158010563131670943525913 : Int) * 8704295196225917108417558071668916351779440681617285726243401147073800304422153151425574103484818225459631259246599679021522868318649202345155390335028528414720 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2))))) + ((q11EdgeS002G024082F00LogUp - q11EdgeS002G024082F00LogDown) / q11EdgeS002G024082F00LogDown)) + ((q11EdgeS002G024082F00LogK : Rat) * L2.hi)) = N3.frac (1765230897764326870562848446864548919221175589879074867668956175019958897741201988642476984469191877774299413987867010014365988604997230047618987816354158010563131670943525913) (830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2338124588778 : Int) * 830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000 ≤ (1765230897763606606964722909658954421419285017023422146750904000972248563274431717488126255855639682121484881840802650458498727506205698301644074098930937091598224389925737447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293991418116820691908383653365235486322578484339777101473150834115291410561990166500072907346240539205386207493352272204721695060982519519879926847844896358552116108168527872 rfl
  have hInt114 : (1765230897763606606964722909658954421419285017023422146750904000972248563274431717488126255855639682121484881840802650458498727506205698301644074098930937091598224389925737447 : Int) * 1099511627776 < ((2338124588778 : Int)+1) * 830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536114858989075028422575482803141088363418589941656550092725282358268951721921839060379945235243132503639295593367210123838453971481431814611363276574175641447883891831472127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2))))) + ((q11EdgeS002G024082F00LogK : Rat) * L2.lo))) = N3.frac (2338124588778) 1099511627776 := root129_rdn_cert (2338124588778 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2338124588780 : Int)-1) * 830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000 < (1765230897764326870562848446864548919221175589879074867668956175019958897741201988642476984469191877774299413987867010014365988604997230047618987816354158010563131670943525913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255823342213733086895081169142816642384425269629334440400927252937708866643146323238014350529694064342974899513185451995240962529775285690545561635385617931334978371466559487 rfl
  have hInt118 : (1765230897764326870562848446864548919221175589879074867668956175019958897741201988642476984469191877774299413987867010014365988604997230047618987816354158010563131670943525913 : Int) * 1099511627776 ≤ (2338124588780 : Int) * 830106277105895720330959136168376574685997074281433651565876116473560362283912005560452852581483671709025503086719482328560149032463951334491290124419072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574282934892162633435877967025559932301571804652099211164948863535851495640765682322438502051789607366050603573534030333319186502688665643945728489033454068665021628533440512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2))))) + ((q11EdgeS002G024082F00LogUp - q11EdgeS002G024082F00LogDown) / q11EdgeS002G024082F00LogDown)) + ((q11EdgeS002G024082F00LogK : Rat) * L2.hi))) = N3.frac (2338124588780) 1099511627776 := root129_rup_cert (2338124588780 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G024082F00LogPositive.lo = N3.frac (1169062294389) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G024082F00LogPositive.hi = N3.frac (584531147195) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2338124588778 : Int) * 549755813888 = (1169062294389 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2))))) + ((q11EdgeS002G024082F00LogK : Rat) * L2.lo))) = q11EdgeS002G024082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2338124588780 : Int) * 274877906944 = (584531147195 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G024082F00LogY * q11EdgeS002G024082F00LogP6) / ((1 : Rat) - (q11EdgeS002G024082F00LogY ^ 2))))) + ((q11EdgeS002G024082F00LogUp - q11EdgeS002G024082F00LogDown) / q11EdgeS002G024082F00LogDown)) + ((q11EdgeS002G024082F00LogK : Rat) * L2.hi))) = q11EdgeS002G024082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G024082F00LogValue : QI := ⟨((1169062294389 : Rat) / 549755813888), ((584531147195 : Rat) / 274877906944)⟩
theorem q11EdgeS002G024082F00LogValue_exact : logI q11EdgeS002G024082F00LogArgument = q11EdgeS002G024082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082F00LogArgument q11EdgeS002G024082F00LogK q11EdgeS002G024082F00LogPositive q11EdgeS002G024082F00LogValue q11EdgeS002G024082F00LogK_exact q11EdgeS002G024082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F00LogArgument = N3.frac (21235294695699603178292257353724435033401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (21235294695699603178292257353724435033401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21235294695699603178292257353724435033400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082F00LogPositive.lo = N3.frac (1169062294389) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G024082F00LogPositive.hi = N3.frac (584531147195) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G024082F00LogValue.lo = N3.frac (1169062294389) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G024082F00LogValue.hi = N3.frac (584531147195) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1169062294389 : Int) * 549755813888 = (1169062294389 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G024082F00LogPositive.lo = q11EdgeS002G024082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (584531147195 : Int) * 274877906944 = (584531147195 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G024082F00LogPositive.hi = q11EdgeS002G024082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082F00AtanMagnitude : Rat := ((48477613499915690567 : Rat) / 3065644755000000000)
def q11EdgeS002G024082F00AtanReduced : Rat := ((3065644755000000000 : Rat) / 48477613499915690567)
def q11EdgeS002G024082F00AtanRatio : Rat := ((3065644755000000000 : Rat) / 48477613499915690567)
def q11EdgeS002G024082F00AtanDown : Rat := ((17382827925 : Rat) / 274877906944)
def q11EdgeS002G024082F00AtanUp : Rat := ((69531311701 : Rat) / 1099511627776)
def q11EdgeS002G024082F00AtanIndex : Nat := 0
theorem q11EdgeS002G024082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082F00AtanArgument = q11EdgeS002G024082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082F00AtanArgument = N3.frac (48477613499915690567) (3065644755000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt5 : (0 : Int) * 3065644755000000000 ≤ (48477613499915690567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48477613499915690567 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082F00AtanMagnitude = N3.frac (48477613499915690567) (3065644755000000000) := rfl
  have hInt8 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48477613499915690567 : Int) * 3065644755000000000 = (48477613499915690567 : Int) * 3065644755000000000 := rfl
  have hBridge11 : q11EdgeS002G024082F00AtanArgument = q11EdgeS002G024082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082F00AtanMagnitude = q11EdgeS002G024082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G024082F00AtanMagnitude = N3.frac (48477613499915690567) (3065644755000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt5 : (1 : Int) * 3065644755000000000 < (48477613499915690567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45411968744915690566 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3065644755000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3065644755000000000 * (48477613499915690567 : Int) = (3065644755000000000 : Int) * 1 * (48477613499915690567 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082F00AtanMagnitude) = N3.frac (3065644755000000000) (48477613499915690567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082F00AtanReduced = N3.frac (3065644755000000000) (48477613499915690567) := rfl
  have hInt14 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3065644755000000000 : Int) * 48477613499915690567 = (3065644755000000000 : Int) * 48477613499915690567 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082F00AtanMagnitude) = q11EdgeS002G024082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082F00AtanIndex_exact : atIdx q11EdgeS002G024082F00AtanReduced = q11EdgeS002G024082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G024082F00AtanReduced = N3.frac (3065644755000000000) (48477613499915690567) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (48477613499915690567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48477613499915690566 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3065644755000000000 : Int) * 8 < (1 : Int) * 48477613499915690567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23952455459915690566 rfl
  have hBridge13 : q11EdgeS002G024082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082F00AtanIndex]
theorem q11EdgeS002G024082F00AtanRatio_exact : (q11EdgeS002G024082F00AtanReduced - (q11EdgeS002G024082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082F00AtanReduced * ((q11EdgeS002G024082F00AtanIndex : Rat) / 4)) = q11EdgeS002G024082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G024082F00AtanReduced = N3.frac (3065644755000000000) (48477613499915690567) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3065644755000000000 : Int) * 1 - (0 : Int) * 48477613499915690567) * (48477613499915690567 : Int) = (3065644755000000000 : Int) * 48477613499915690567 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082F00AtanReduced - ((q11EdgeS002G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3065644755000000000) (48477613499915690567) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3065644755000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 48477613499915690567 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082F00AtanReduced * ((q11EdgeS002G024082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082F00AtanReduced * ((q11EdgeS002G024082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3065644755000000000 : Int) * 1 * (48477613499915690567 : Int) = (3065644755000000000 : Int) * 48477613499915690567 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082F00AtanReduced - ((q11EdgeS002G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082F00AtanReduced * ((q11EdgeS002G024082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3065644755000000000) (48477613499915690567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082F00AtanRatio = N3.frac (3065644755000000000) (48477613499915690567) := rfl
  have hInt35 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (48477613499915690567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3065644755000000000 : Int) * 48477613499915690567 = (3065644755000000000 : Int) * 48477613499915690567 := rfl
  have hBridge38 : ((q11EdgeS002G024082F00AtanReduced - ((q11EdgeS002G024082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082F00AtanReduced * ((q11EdgeS002G024082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082F00AtanDown_exact : rdn q11EdgeS002G024082F00AtanRatio = q11EdgeS002G024082F00AtanDown := by
  have hBridge1 : q11EdgeS002G024082F00AtanRatio = N3.frac (3065644755000000000) (48477613499915690567) := rfl
  have hInt2 : 0 < (48477613499915690567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69531311700 : Int) * 48477613499915690567 ≤ (3065644755000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18240910345173266100 rfl
  have hInt4 : (3065644755000000000 : Int) * 1099511627776 < ((69531311700 : Int)+1) * 48477613499915690567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30236703154742424466 rfl
  have hBridge5 : (rdn q11EdgeS002G024082F00AtanRatio) = N3.frac (69531311700) 1099511627776 := root129_rdn_cert (69531311700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69531311700 : Int) * 274877906944 = (17382827925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082F00AtanRatio) = q11EdgeS002G024082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082F00AtanUp_exact : rup q11EdgeS002G024082F00AtanRatio = q11EdgeS002G024082F00AtanUp := by
  have hBridge1 : q11EdgeS002G024082F00AtanRatio = N3.frac (3065644755000000000) (48477613499915690567) := rfl
  have hInt2 : 0 < (48477613499915690567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69531311701 : Int)-1) * 48477613499915690567 < (3065644755000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18240910345173266099 rfl
  have hInt4 : (3065644755000000000 : Int) * 1099511627776 ≤ (69531311701 : Int) * 48477613499915690567 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30236703154742424467 rfl
  have hBridge5 : (rup q11EdgeS002G024082F00AtanRatio) = N3.frac (69531311701) 1099511627776 := root129_rup_cert (69531311701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082F00AtanUp = N3.frac (69531311701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69531311701 : Int) * 1099511627776 = (69531311701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082F00AtanRatio) = q11EdgeS002G024082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082F00AtanH0 : Rat := ((189369987578966706292720122485572114993516668331673526072789460284842200405545888344609007153148612056389624957732177 : Rat) / (77 * 2 ^ 380))
def q11EdgeS002G024082F00AtanH1 : Rat := ((2503623732663245195714313682263157220841725150244723862637856785356633509603677924985505082357 : Rat) / (231 * 2 ^ 304))
def q11EdgeS002G024082F00AtanH2 : Rat := ((33120071009712994154867296712206305754859784571185669250300923412787237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G024082F00AtanH3 : Rat := ((62604207685921341922285397618519808624008015831 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G024082F00AtanH4 : Rat := ((828417036625026119359871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G024082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082F00AtanP1 : Rat := ((302162706670159805625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G024082F00AtanP2 : Rat := ((91302301302237037089282207575337781640625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G024082F00AtanP3 : Rat := ((27588150486698399474142232592047042964027639819249943603515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G024082F00AtanP4 : Rat := ((8336110223084474958694842568484089388798638540206700817981724701905493316650390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G024082F00AtanP5 : Rat := ((2518861628107994626879338985011258367050555806127167174863327761975968347855243355413193607330322265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G024082F00AtanP6 : Rat := ((761106047276717135780446118860297483176766876882651597253475834661870621864770842479992601193610231082282125949859619140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G024082F00AtanH6_exact : hsum (-q11EdgeS002G024082F00AtanDown ^ 2) 6 0 = q11EdgeS002G024082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge8 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (-302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082F00AtanH5_exact : hsum (-q11EdgeS002G024082F00AtanDown ^ 2) 5 1 = q11EdgeS002G024082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge8 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (-302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-302162706670159805625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH6)) = q11EdgeS002G024082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F00AtanDown ^ 2) 5 0 q11EdgeS002G024082F00AtanH6 q11EdgeS002G024082F00AtanH5 q11EdgeS002G024082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f12864ead4b6bb91 : q11EdgeS002G024082F00AtanH4 = N3.frac (828417036625026119359871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanH4_exact : hsum (-q11EdgeS002G024082F00AtanDown ^ 2) 4 2 = q11EdgeS002G024082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge8 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (-302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F00AtanH4 = N3.frac (828417036625026119359871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f12864ead4b6bb91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-302162706670159805625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-302162706670159805625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH5) = N3.frac (-302162706670159805625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-302162706670159805625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828417036625026119359871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH5)) = N3.frac (828417036625026119359871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828417036625026119359871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828417036625026119359871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH5)) = q11EdgeS002G024082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F00AtanDown ^ 2) 4 1 q11EdgeS002G024082F00AtanH5 q11EdgeS002G024082F00AtanH4 q11EdgeS002G024082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0fe52f019f4030f5 : q11EdgeS002G024082F00AtanH3 = N3.frac (62604207685921341922285397618519808624008015831) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanH3_exact : hsum (-q11EdgeS002G024082F00AtanDown ^ 2) 3 3 = q11EdgeS002G024082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge8 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (-302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F00AtanH3 = N3.frac (62604207685921341922285397618519808624008015831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0fe52f019f4030f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F00AtanH4 = N3.frac (828417036625026119359871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f12864ead4b6bb91
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-302162706670159805625 : Int) * (828417036625026119359871 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-27812970448698977754169291036853910976119375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH4) = N3.frac (-27812970448698977754169291036853910976119375) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-27812970448698977754169291036853910976119375 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62604207685921341922285397618519808624008015831 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH4)) = N3.frac (62604207685921341922285397618519808624008015831) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62604207685921341922285397618519808624008015831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62604207685921341922285397618519808624008015831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH4)) = q11EdgeS002G024082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F00AtanDown ^ 2) 3 2 q11EdgeS002G024082F00AtanH4 q11EdgeS002G024082F00AtanH3 q11EdgeS002G024082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5f7e18d266acd15d : q11EdgeS002G024082F00AtanH2 = N3.frac (33120071009712994154867296712206305754859784571185669250300923412787237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanH2_exact : hsum (-q11EdgeS002G024082F00AtanDown ^ 2) 2 4 = q11EdgeS002G024082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge8 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (-302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F00AtanH2 = N3.frac (33120071009712994154867296712206305754859784571185669250300923412787237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5f7e18d266acd15d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F00AtanH3 = N3.frac (62604207685921341922285397618519808624008015831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0fe52f019f4030f5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-302162706670159805625 : Int) * (62604207685921341922285397618519808624008015831 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-18916656843318814432493175000375847012235471476863209283744882849375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH3) = N3.frac (-18916656843318814432493175000375847012235471476863209283744882849375) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-18916656843318814432493175000375847012235471476863209283744882849375 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33120071009712994154867296712206305754859784571185669250300923412787237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH3)) = N3.frac (33120071009712994154867296712206305754859784571185669250300923412787237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33120071009712994154867296712206305754859784571185669250300923412787237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33120071009712994154867296712206305754859784571185669250300923412787237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH3)) = q11EdgeS002G024082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F00AtanDown ^ 2) 2 3 q11EdgeS002G024082F00AtanH3 q11EdgeS002G024082F00AtanH2 q11EdgeS002G024082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b642e72936a724f : q11EdgeS002G024082F00AtanH1 = N3.frac (2503623732663245195714313682263157220841725150244723862637856785356633509603677924985505082357) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanH1_exact : hsum (-q11EdgeS002G024082F00AtanDown ^ 2) 1 5 = q11EdgeS002G024082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge8 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (-302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F00AtanH1 = N3.frac (2503623732663245195714313682263157220841725150244723862637856785356633509603677924985505082357) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6b642e72936a724f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F00AtanH2 = N3.frac (33120071009712994154867296712206305754859784571185669250300923412787237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5f7e18d266acd15d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-302162706670159805625 : Int) * (33120071009712994154867296712206305754859784571185669250300923412787237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-2001530060280554189470468619065557857894636917236532715289416082654750568250965677480161625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH2) = N3.frac (-2001530060280554189470468619065557857894636917236532715289416082654750568250965677480161625) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-2001530060280554189470468619065557857894636917236532715289416082654750568250965677480161625 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2503623732663245195714313682263157220841725150244723862637856785356633509603677924985505082357 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH2)) = N3.frac (2503623732663245195714313682263157220841725150244723862637856785356633509603677924985505082357) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2503623732663245195714313682263157220841725150244723862637856785356633509603677924985505082357 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2503623732663245195714313682263157220841725150244723862637856785356633509603677924985505082357 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH2)) = q11EdgeS002G024082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F00AtanDown ^ 2) 1 4 q11EdgeS002G024082F00AtanH2 q11EdgeS002G024082F00AtanH1 q11EdgeS002G024082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9cff6467bc435e75 : q11EdgeS002G024082F00AtanH0 = N3.frac (189369987578966706292720122485572114993516668331673526072789460284842200405545888344609007153148612056389624957732177) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanH0_exact : hsum (-q11EdgeS002G024082F00AtanDown ^ 2) 0 6 = q11EdgeS002G024082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge8 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (-302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F00AtanH0 = N3.frac (189369987578966706292720122485572114993516668331673526072789460284842200405545888344609007153148612056389624957732177) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9cff6467bc435e75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F00AtanH1 = N3.frac (2503623732663245195714313682263157220841725150244723862637856785356633509603677924985505082357) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6b642e72936a724f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-302162706670159805625 : Int) * (2503623732663245195714313682263157220841725150244723862637856785356633509603677924985505082357 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-252167241181724916372757996369026443429576907441436016711701723090335619784437722822149198485044464992272245619375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH1) = N3.frac (-252167241181724916372757996369026443429576907441436016711701723090335619784437722822149198485044464992272245619375) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-252167241181724916372757996369026443429576907441436016711701723090335619784437722822149198485044464992272245619375 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189369987578966706292720122485572114993516668331673526072789460284842200405545888344609007153148612056389624957732177 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH1)) = N3.frac (189369987578966706292720122485572114993516668331673526072789460284842200405545888344609007153148612056389624957732177) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189369987578966706292720122485572114993516668331673526072789460284842200405545888344609007153148612056389624957732177 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189369987578966706292720122485572114993516668331673526072789460284842200405545888344609007153148612056389624957732177 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082F00AtanDown ^ 2)) * q11EdgeS002G024082F00AtanH1)) = q11EdgeS002G024082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F00AtanDown ^ 2) 0 5 q11EdgeS002G024082F00AtanH1 q11EdgeS002G024082F00AtanH0 q11EdgeS002G024082F00AtanH1_exact hBridge33
theorem q11EdgeS002G024082F00AtanP0_exact : (q11EdgeS002G024082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G024082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a211ca0d36d5fe81 : q11EdgeS002G024082F00AtanP1 = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanP1_exact : (q11EdgeS002G024082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G024082F00AtanP1 = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a211ca0d36d5fe81
  have hBridge2 : q11EdgeS002G024082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge10 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (302162706670159805625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F00AtanP0 * (q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302162706670159805625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (302162706670159805625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F00AtanP0 * (q11EdgeS002G024082F00AtanDown ^ 2)) = q11EdgeS002G024082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00AtanDown ^ 2) 0 q11EdgeS002G024082F00AtanP0 q11EdgeS002G024082F00AtanP1 q11EdgeS002G024082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d6535d621442c6c9 : q11EdgeS002G024082F00AtanP2 = N3.frac (91302301302237037089282207575337781640625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanP2_exact : (q11EdgeS002G024082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G024082F00AtanP2 = N3.frac (91302301302237037089282207575337781640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d6535d621442c6c9
  have hBridge2 : q11EdgeS002G024082F00AtanP1 = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a211ca0d36d5fe81
  have hBridge3 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge10 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302162706670159805625 : Int) * (302162706670159805625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (91302301302237037089282207575337781640625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F00AtanP1 * (q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (91302301302237037089282207575337781640625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91302301302237037089282207575337781640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (91302301302237037089282207575337781640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F00AtanP1 * (q11EdgeS002G024082F00AtanDown ^ 2)) = q11EdgeS002G024082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00AtanDown ^ 2) 1 q11EdgeS002G024082F00AtanP1 q11EdgeS002G024082F00AtanP2 q11EdgeS002G024082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83dddc27aa0e77a5 : q11EdgeS002G024082F00AtanP3 = N3.frac (27588150486698399474142232592047042964027639819249943603515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanP3_exact : (q11EdgeS002G024082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G024082F00AtanP3 = N3.frac (27588150486698399474142232592047042964027639819249943603515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_83dddc27aa0e77a5
  have hBridge2 : q11EdgeS002G024082F00AtanP2 = N3.frac (91302301302237037089282207575337781640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d6535d621442c6c9
  have hBridge3 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge10 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91302301302237037089282207575337781640625 : Int) * (302162706670159805625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (27588150486698399474142232592047042964027639819249943603515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F00AtanP2 * (q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (27588150486698399474142232592047042964027639819249943603515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27588150486698399474142232592047042964027639819249943603515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (27588150486698399474142232592047042964027639819249943603515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F00AtanP2 * (q11EdgeS002G024082F00AtanDown ^ 2)) = q11EdgeS002G024082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00AtanDown ^ 2) 2 q11EdgeS002G024082F00AtanP2 q11EdgeS002G024082F00AtanP3 q11EdgeS002G024082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4c9d876c1820bba0 : q11EdgeS002G024082F00AtanP4 = N3.frac (8336110223084474958694842568484089388798638540206700817981724701905493316650390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanP4_exact : (q11EdgeS002G024082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G024082F00AtanP4 = N3.frac (8336110223084474958694842568484089388798638540206700817981724701905493316650390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4c9d876c1820bba0
  have hBridge2 : q11EdgeS002G024082F00AtanP3 = N3.frac (27588150486698399474142232592047042964027639819249943603515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_83dddc27aa0e77a5
  have hBridge3 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge10 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27588150486698399474142232592047042964027639819249943603515625 : Int) * (302162706670159805625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (8336110223084474958694842568484089388798638540206700817981724701905493316650390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F00AtanP3 * (q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (8336110223084474958694842568484089388798638540206700817981724701905493316650390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8336110223084474958694842568484089388798638540206700817981724701905493316650390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (8336110223084474958694842568484089388798638540206700817981724701905493316650390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F00AtanP3 * (q11EdgeS002G024082F00AtanDown ^ 2)) = q11EdgeS002G024082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00AtanDown ^ 2) 3 q11EdgeS002G024082F00AtanP3 q11EdgeS002G024082F00AtanP4 q11EdgeS002G024082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5f65768d32c73000 : q11EdgeS002G024082F00AtanP5 = N3.frac (2518861628107994626879338985011258367050555806127167174863327761975968347855243355413193607330322265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanP5_exact : (q11EdgeS002G024082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G024082F00AtanP5 = N3.frac (2518861628107994626879338985011258367050555806127167174863327761975968347855243355413193607330322265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f65768d32c73000
  have hBridge2 : q11EdgeS002G024082F00AtanP4 = N3.frac (8336110223084474958694842568484089388798638540206700817981724701905493316650390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4c9d876c1820bba0
  have hBridge3 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge10 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8336110223084474958694842568484089388798638540206700817981724701905493316650390625 : Int) * (302162706670159805625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2518861628107994626879338985011258367050555806127167174863327761975968347855243355413193607330322265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F00AtanP4 * (q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (2518861628107994626879338985011258367050555806127167174863327761975968347855243355413193607330322265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2518861628107994626879338985011258367050555806127167174863327761975968347855243355413193607330322265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2518861628107994626879338985011258367050555806127167174863327761975968347855243355413193607330322265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F00AtanP4 * (q11EdgeS002G024082F00AtanDown ^ 2)) = q11EdgeS002G024082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00AtanDown ^ 2) 4 q11EdgeS002G024082F00AtanP4 q11EdgeS002G024082F00AtanP5 q11EdgeS002G024082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e62c5f63e1cb9d8d : q11EdgeS002G024082F00AtanP6 = N3.frac (761106047276717135780446118860297483176766876882651597253475834661870621864770842479992601193610231082282125949859619140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanP6_exact : (q11EdgeS002G024082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G024082F00AtanP6 = N3.frac (761106047276717135780446118860297483176766876882651597253475834661870621864770842479992601193610231082282125949859619140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e62c5f63e1cb9d8d
  have hBridge2 : q11EdgeS002G024082F00AtanP5 = N3.frac (2518861628107994626879338985011258367050555806127167174863327761975968347855243355413193607330322265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f65768d32c73000
  have hBridge3 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17382827925 : Int) * (17382827925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (302162706670159805625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F00AtanDown ^ 2) = (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanDown) := pow_two q11EdgeS002G024082F00AtanDown
  have hBridge10 : (q11EdgeS002G024082F00AtanDown ^ 2) = N3.frac (302162706670159805625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2518861628107994626879338985011258367050555806127167174863327761975968347855243355413193607330322265625 : Int) * (302162706670159805625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (761106047276717135780446118860297483176766876882651597253475834661870621864770842479992601193610231082282125949859619140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F00AtanP5 * (q11EdgeS002G024082F00AtanDown ^ 2)) = N3.frac (761106047276717135780446118860297483176766876882651597253475834661870621864770842479992601193610231082282125949859619140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (761106047276717135780446118860297483176766876882651597253475834661870621864770842479992601193610231082282125949859619140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (761106047276717135780446118860297483176766876882651597253475834661870621864770842479992601193610231082282125949859619140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F00AtanP5 * (q11EdgeS002G024082F00AtanDown ^ 2)) = q11EdgeS002G024082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F00AtanDown ^ 2) 5 q11EdgeS002G024082F00AtanP5 q11EdgeS002G024082F00AtanP6 q11EdgeS002G024082F00AtanP5_exact hBridge19
def q11EdgeS002G024082F00AtanSeries : QI := ⟨((3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175 : Rat) / (1001 * 2 ^ 494)), ((3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS002G024082F00AtanShifted : QI := ⟨((3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175 : Rat) / (1001 * 2 ^ 494)), ((3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS002G024082F00AtanPositive : QI := ⟨((7361227980521288620199293300456462482818602379534191721087924228445972157970169350356846289756631471024970716040313761668988689603880204149530399377643119011814369007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7361227980525729522311899617774898122804798304858286992524538755919705810838975948531291134481026390789441304823687823523786803602215605754666704554287343524736997649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G024082F00AtanValue : QI := ⟨((1657669980039 : Rat) / 1099511627776), ((1657669980041 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ecd6da2ffbf92913 : q11EdgeS002G024082F00AtanSeries.lo = N3.frac (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0649d1f8f178c709 : q11EdgeS002G024082F00AtanSeries.hi = N3.frac (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanSeries_exact : atser q11EdgeS002G024082F00AtanRatio = q11EdgeS002G024082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082F00AtanRatio q11EdgeS002G024082F00AtanDown q11EdgeS002G024082F00AtanUp q11EdgeS002G024082F00AtanH0 q11EdgeS002G024082F00AtanP6 q11EdgeS002G024082F00AtanSeries
    q11EdgeS002G024082F00AtanDown_exact q11EdgeS002G024082F00AtanUp_exact q11EdgeS002G024082F00AtanH0_exact q11EdgeS002G024082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F00AtanDown = N3.frac (17382827925) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G024082F00AtanUp = N3.frac (69531311701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082F00AtanH0 = N3.frac (189369987578966706292720122485572114993516668331673526072789460284842200405545888344609007153148612056389624957732177) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9cff6467bc435e75
  have hBridge7 : q11EdgeS002G024082F00AtanP6 = N3.frac (761106047276717135780446118860297483176766876882651597253475834661870621864770842479992601193610231082282125949859619140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e62c5f63e1cb9d8d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (17382827925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17382827925 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (17382827925 : Int) * (189369987578966706292720122485572114993516668331673526072789460284842200405545888344609007153148612056389624957732177 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (3291785908244565604790368569351623370110612736228777731001300212885033455427969392785601472748276445328801247395543831026642725 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanH0) = N3.frac (3291785908244565604790368569351623370110612736228777731001300212885033455427969392785601472748276445328801247395543831026642725) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17382827925 : Int) * (761106047276717135780446118860297483176766876882651597253475834661870621864770842479992601193610231082282125949859619140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (13230175452488088830170355463882648264372320978690793132783573042073047578488054174386991641821676256422796711689586937427520751953125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanP6) = N3.frac (13230175452488088830170355463882648264372320978690793132783573042073047578488054174386991641821676256422796711689586937427520751953125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13230175452488088830170355463882648264372320978690793132783573042073047578488054174386991641821676256422796711689586937427520751953125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (13230175452488088830170355463882648264372320978690793132783573042073047578488054174386991641821676256422796711689586937427520751953125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanP6) / (13 : Rat)) = N3.frac (13230175452488088830170355463882648264372320978690793132783573042073047578488054174386991641821676256422796711689586937427520751953125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((3291785908244565604790368569351623370110612736228777731001300212885033455427969392785601472748276445328801247395543831026642725 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (13230175452488088830170355463882648264372320978690793132783573042073047578488054174386991641821676256422796711689586937427520751953125 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanH0) - ((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanP6) / (13 : Rat))) = N3.frac (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((3291785908244565604790368569351623370110612736228777731001300212885033455427969392785601472748276445328801247395543831026642725 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (13230175452488088830170355463882648264372320978690793132783573042073047578488054174386991641821676256422796711689586937427520751953125 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3233364043910365004231925590946570051180894283105911575664370599063076937641511517895047153675032631129904383557135902515341653133486258870728202803425 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanH0) + ((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanP6) / (13 : Rat))) = N3.frac (3233364043910365004231925590946570051180894283105911575664370599063076937641511517895047153675032631129904383557135902515341653133486258870728202803425) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((69531311701 : Int) * 274877906944 - (17382827925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G024082F00AtanUp - q11EdgeS002G024082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((3233364043910365004231925590946570051180894283105911575664370599063076937641511517895047153675032631129904383557135902515341653133486258870728202803425 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanH0) + ((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G024082F00AtanUp - q11EdgeS002G024082F00AtanDown)) = N3.frac (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082F00AtanSeries.lo = N3.frac (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ecd6da2ffbf92913
  have hBridge52 : q11EdgeS002G024082F00AtanSeries.hi = N3.frac (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0649d1f8f178c709
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanH0) - ((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanP6) / (13 : Rat))) = q11EdgeS002G024082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanH0) + ((q11EdgeS002G024082F00AtanDown * q11EdgeS002G024082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G024082F00AtanUp - q11EdgeS002G024082F00AtanDown)) = q11EdgeS002G024082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dcf379972dcfd8db : q11EdgeS002G024082F00AtanShifted.lo = N3.frac (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df8e5798def7ca18 : q11EdgeS002G024082F00AtanShifted.hi = N3.frac (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanShifted_exact : atanS q11EdgeS002G024082F00AtanReduced = q11EdgeS002G024082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082F00AtanReduced q11EdgeS002G024082F00AtanRatio q11EdgeS002G024082F00AtanIndex q11EdgeS002G024082F00AtanSeries q11EdgeS002G024082F00AtanShifted
    q11EdgeS002G024082F00AtanIndex_exact q11EdgeS002G024082F00AtanRatio_exact q11EdgeS002G024082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F00AtanSeries.lo = N3.frac (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ecd6da2ffbf92913
  have hBridge5 : q11EdgeS002G024082F00AtanSeries.hi = N3.frac (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0649d1f8f178c709
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082F00AtanSeries.lo) = N3.frac (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082F00AtanSeries.hi) = N3.frac (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082F00AtanShifted.lo = N3.frac (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dcf379972dcfd8db
  have hBridge17 : q11EdgeS002G024082F00AtanShifted.hi = N3.frac (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df8e5798def7ca18
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082F00AtanSeries.lo) = q11EdgeS002G024082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082F00AtanSeries.hi) = q11EdgeS002G024082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c7c1fb6ed8da7896 : q11EdgeS002G024082F00AtanPositive.lo = N3.frac (7361227980521288620199293300456462482818602379534191721087924228445972157970169350356846289756631471024970716040313761668988689603880204149530399377643119011814369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bebd0ed881c4fb3e : q11EdgeS002G024082F00AtanPositive.hi = N3.frac (7361227980525729522311899617774898122804798304858286992524538755919705810838975948531291134481026390789441304823687823523786803602215605754666704554287343524736997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G024082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F00AtanPositive_exact : atanP q11EdgeS002G024082F00AtanMagnitude = q11EdgeS002G024082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082F00AtanMagnitude q11EdgeS002G024082F00AtanReduced q11EdgeS002G024082F00AtanShifted q11EdgeS002G024082F00AtanPositive
    q11EdgeS002G024082F00AtanReduced_exact q11EdgeS002G024082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F00AtanMagnitude = N3.frac (48477613499915690567) (3065644755000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt7 : (1 : Int) * 3065644755000000000 < (48477613499915690567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45411968744915690566 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082F00AtanShifted.lo = N3.frac (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dcf379972dcfd8db
  have hBridge24 : q11EdgeS002G024082F00AtanShifted.hi = N3.frac (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df8e5798def7ca18
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (3233364043956929200265199350782721931609431405594743255795442943276950325761819993248743878235001734602830932621220592699525489556620219589463772125409 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7361227980521288620199293300456462482818602379534191721087924228445972157970169350356846289756631471024970716040313761668988689603880204149530399377643119011814369007 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082F00AtanShifted.hi) = N3.frac (7361227980521288620199293300456462482818602379534191721087924228445972157970169350356846289756631471024970716040313761668988689603880204149530399377643119011814369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (3233364043910362966784905907780890204946152845178078862326939880680934488971263038645720066514689775533191543018992413404648052937097895032532402022175 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7361227980525729522311899617774898122804798304858286992524538755919705810838975948531291134481026390789441304823687823523786803602215605754666704554287343524736997649 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082F00AtanShifted.lo) = N3.frac (7361227980525729522311899617774898122804798304858286992524538755919705810838975948531291134481026390789441304823687823523786803602215605754666704554287343524736997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082F00AtanPositive.lo = N3.frac (7361227980521288620199293300456462482818602379534191721087924228445972157970169350356846289756631471024970716040313761668988689603880204149530399377643119011814369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7c1fb6ed8da7896
  have hBridge46 : q11EdgeS002G024082F00AtanPositive.hi = N3.frac (7361227980525729522311899617774898122804798304858286992524538755919705810838975948531291134481026390789441304823687823523786803602215605754666704554287343524736997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bebd0ed881c4fb3e
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7361227980521288620199293300456462482818602379534191721087924228445972157970169350356846289756631471024970716040313761668988689603880204149530399377643119011814369007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7361227980521288620199293300456462482818602379534191721087924228445972157970169350356846289756631471024970716040313761668988689603880204149530399377643119011814369007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082F00AtanShifted.hi) = q11EdgeS002G024082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7361227980525729522311899617774898122804798304858286992524538755919705810838975948531291134481026390789441304823687823523786803602215605754666704554287343524736997649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7361227980525729522311899617774898122804798304858286992524538755919705810838975948531291134481026390789441304823687823523786803602215605754666704554287343524736997649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082F00AtanShifted.lo) = q11EdgeS002G024082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082F00AtanValue_exact : atanI q11EdgeS002G024082F00AtanArgument = q11EdgeS002G024082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082F00AtanArgument q11EdgeS002G024082F00AtanMagnitude q11EdgeS002G024082F00AtanPositive q11EdgeS002G024082F00AtanValue
    q11EdgeS002G024082F00AtanMagnitude_exact q11EdgeS002G024082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F00AtanArgument = N3.frac (48477613499915690567) (3065644755000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3065644755000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065644754999999999 rfl
  have hInt7 : (0 : Int) * 3065644755000000000 ≤ (48477613499915690567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48477613499915690567 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082F00AtanPositive.lo = N3.frac (7361227980521288620199293300456462482818602379534191721087924228445972157970169350356846289756631471024970716040313761668988689603880204149530399377643119011814369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7c1fb6ed8da7896
  have hBridge10 : q11EdgeS002G024082F00AtanPositive.hi = N3.frac (7361227980525729522311899617774898122804798304858286992524538755919705810838975948531291134481026390789441304823687823523786803602215605754666704554287343524736997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bebd0ed881c4fb3e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1657669980039 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7361227980521288620199293300456462482818602379534191721087924228445972157970169350356846289756631471024970716040313761668988689603880204149530399377643119011814369007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2297525931823509290238286685313840858416592415723453195704016051614263648100259081026834230450525412299749197380428177225191068319019088031421469485709442032894738432 rfl
  have hInt13 : (7361227980521288620199293300456462482818602379534191721087924228445972157970169350356846289756631471024970716040313761668988689603880204149530399377643119011814369007 : Int) * 1099511627776 < ((1657669980039 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2585083910155097309156992731909533316668324366788478244936634130549794337147530584192582033872217498842417612076646868897220531141867745705448008914290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G024082F00AtanPositive.lo) = N3.frac (1657669980039) 1099511627776 := root129_rdn_cert (1657669980039 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1657669980041 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7361227980525729522311899617774898122804798304858286992524538755919705810838975948531291134481026390789441304823687823523786803602215605754666704554287343524736997649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2297739600470551895496957123205062706486207884988118864357327619502280596165470643858442293025754105242324583389337209267348642128234361420938502518469607343075098623 rfl
  have hInt17 : (7361227980525729522311899617774898122804798304858286992524538755919705810838975948531291134481026390789441304823687823523786803602215605754666704554287343524736997649 : Int) * 1099511627776 ≤ (1657669980041 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2584870241508054703898322294018311468598708897523812576283322562661777389082319021360973971296988805899842226067737836855062957332652472315930975881530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G024082F00AtanPositive.hi) = N3.frac (1657669980041) 1099511627776 := root129_rup_cert (1657669980041 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082F00AtanValue.lo = N3.frac (1657669980039) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G024082F00AtanValue.hi = N3.frac (1657669980041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657669980039 : Int) * 1099511627776 = (1657669980039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082F00AtanPositive.lo) = q11EdgeS002G024082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657669980041 : Int) * 1099511627776 = (1657669980041 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082F00AtanPositive.hi) = q11EdgeS002G024082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082F00 : EV := ⟨⟨((31497329255 : Rat) / 68719476736), ((125989317021 : Rat) / 274877906944)⟩, ⟨((1169062294389 : Rat) / 1099511627776), ((584531147195 : Rat) / 549755813888)⟩, ⟨((1657669980039 : Rat) / 1099511627776), ((1657669980041 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G024082F00AtU_exact : edge q11EdgeS002G024082F00U q11EdgeS002G024082Y = q11EdgeS002G024082F00 := by
  refine q11Edge082_exact q11EdgeS002G024082F00U q11EdgeS002G024082Y q11EdgeS002G024082F00LogArgument q11EdgeS002G024082F00AtanArgument q11EdgeS002G024082F00LogValue q11EdgeS002G024082F00AtanValue q11EdgeS002G024082F00
    q11EdgeS002G024082F00LogArgument_exact q11EdgeS002G024082F00AtanArgument_exact q11EdgeS002G024082F00LogValue_exact q11EdgeS002G024082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F00U = N3.frac (145432840499747071701) (50322585762570245000) := rfl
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
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (145432840499747071701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145432840499747071701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082F00LogValue.lo = N3.frac (1169062294389) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G024082F00LogValue.hi = N3.frac (584531147195) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1169062294389 : Int) * (1099511627776 : Int) = (1169062294389 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.lo) = N3.frac (1169062294389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (584531147195 : Int) * (549755813888 : Int) = (584531147195 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.hi) = N3.frac (584531147195) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082F00AtanValue.lo = N3.frac (1657669980039) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G024082F00AtanValue.hi = N3.frac (1657669980041) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1169062294389 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (69550666613 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.lo) - (1 : Rat)) = N3.frac (69550666613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (145432840499747071701 : Int) * (69550666613 : Int) * (55330268185700972333493125120000 : Int) = (10114951004179512894699257818713 : Int) * 50322585762570245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.lo) - (1 : Rat))) = N3.frac (10114951004179512894699257818713) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (1657669980039 : Int) * (172907088080315538542166016 : Int) = (47642130748382953551046875 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082F00AtanValue.lo) = N3.frac (47642130748382953551046875) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((10114951004179512894699257818713 : Int) * 172907088080315538542166016 + (47642130748382953551046875 : Int) * 55330268185700972333493125120000) * (55330268185700972333493125120000 : Int) = (25360432843662058031034257818713 : Int) * 55330268185700972333493125120000 * 172907088080315538542166016 := rfl
  have hBridge57 : ((q11EdgeS002G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F00AtanValue.lo)) = N3.frac (25360432843662058031034257818713) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((584531147195 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (34775333307 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.hi) - (1 : Rat)) = N3.frac (34775333307) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (145432840499747071701 : Int) * (34775333307 : Int) * (27665134092850486166746562560000 : Int) = (5057475502162472867599502445207 : Int) * 50322585762570245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.hi) - (1 : Rat))) = N3.frac (5057475502162472867599502445207) (27665134092850486166746562560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (1657669980041 : Int) * (172907088080315538542166016 : Int) = (47642130748440434390203125 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082F00AtanValue.hi) = N3.frac (47642130748440434390203125) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((5057475502162472867599502445207 : Int) * 172907088080315538542166016 + (47642130748440434390203125 : Int) * 27665134092850486166746562560000) * (27665134092850486166746562560000 : Int) = (12680216421912942370032002445207 : Int) * 27665134092850486166746562560000 * 172907088080315538542166016 := rfl
  have hBridge77 : ((q11EdgeS002G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F00AtanValue.hi)) = N3.frac (12680216421912942370032002445207) (27665134092850486166746562560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55330268185700972333493125120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (503957268080 : Int) * 55330268185700972333493125120000 ≤ (25360432843662058031034257818713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39201813565792320136363573772288 rfl
  have hInt80 : (25360432843662058031034257818713 : Int) * 1099511627776 < ((503957268080 : Int)+1) * 55330268185700972333493125120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16128454619908652197129551347711 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F00AtanValue.lo))) = N3.frac (503957268080) 1099511627776 := root129_rdn_cert (503957268080 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27665134092850486166746562560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((503957268084 : Int)-1) * 27665134092850486166746562560000 < (12680216421912942370032002445207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26670190263585861773710046789631 rfl
  have hInt84 : (12680216421912942370032002445207 : Int) * 1099511627776 ≤ (503957268084 : Int) * 27665134092850486166746562560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 994943829264624393036515770368 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F00AtanValue.hi))) = N3.frac (503957268084) 1099511627776 := root129_rup_cert (503957268084 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082F00.g.lo = N3.frac (31497329255) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (503957268080 : Int) * 68719476736 = (31497329255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F00AtanValue.lo))) = q11EdgeS002G024082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082F00.g.hi = N3.frac (125989317021) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (503957268084 : Int) * 274877906944 = (125989317021 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F00AtanValue.hi))) = q11EdgeS002G024082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082F00.l.lo = N3.frac (1169062294389) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1169062294389 : Int) * 1099511627776 = (1169062294389 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.lo) = q11EdgeS002G024082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082F00.l.hi = N3.frac (584531147195) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (584531147195 : Int) * 549755813888 = (584531147195 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F00LogValue.hi) = q11EdgeS002G024082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082F00.a.lo = N3.frac (1657669980039) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657669980039 : Int) * 1099511627776 = (1657669980039 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G024082F00AtanValue.lo = q11EdgeS002G024082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082F00.a.hi = N3.frac (1657669980041) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657669980041 : Int) * 1099511627776 = (1657669980041 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G024082F00AtanValue.hi = q11EdgeS002G024082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082F00_exact : edge (q11EdgeS002G024082X + frequencyEdge 0) q11EdgeS002G024082Y = q11EdgeS002G024082F00 := by
  rw [q11EdgeS002G024082F00U_exact]
  exact q11EdgeS002G024082F00AtU_exact

end Li2Lean.P0.Q11Data
end
