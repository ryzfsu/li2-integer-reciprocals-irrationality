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
def q11EdgeS002G024082F02U : Rat := ((246078012024887561701 : Rat) / 50322585762570245000)
def q11EdgeS002G024082F02LogArgument : Rat := ((60638971601995438504663227551421082013401 : Rat) / 2532362637831237526480028559360025000000)
def q11EdgeS002G024082F02AtanArgument : Rat := ((246078012024887561701 : Rat) / 9196934265000000000)
theorem q11EdgeS002G024082F02U_exact : q11EdgeS002G024082X + frequencyEdge 2 = q11EdgeS002G024082F02U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 2 + (5 : Int) * 50322585762570245000) * (50322585762570245000 : Int) = (246078012024887561701 : Int) * 50322585762570245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G024082X + frequencyEdge 2) = N3.frac (246078012024887561701) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082F02U = N3.frac (246078012024887561701) (50322585762570245000) := rfl
  have hInt9 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (246078012024887561701 : Int) * 50322585762570245000 = (246078012024887561701 : Int) * 50322585762570245000 := rfl
  have hBridge12 : (q11EdgeS002G024082X + frequencyEdge 2) = q11EdgeS002G024082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082F02LogArgument_exact : q11EdgeS002G024082F02U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082F02LogArgument := by
  have hBridge1 : q11EdgeS002G024082F02U = N3.frac (246078012024887561701) (50322585762570245000) := rfl
  have hInt2 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246078012024887561701 : Int) * (246078012024887561701 : Int) * (2532362637831237526480028559360025000000 : Int) = (60554388002120707414438227551421082013401 : Int) * 50322585762570245000 * 50322585762570245000 := rfl
  have hBridge6 : (q11EdgeS002G024082F02U * q11EdgeS002G024082F02U) = N3.frac (60554388002120707414438227551421082013401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02U ^ 2) = (q11EdgeS002G024082F02U * q11EdgeS002G024082F02U) := pow_two q11EdgeS002G024082F02U
  have hBridge8 : (q11EdgeS002G024082F02U ^ 2) = N3.frac (60554388002120707414438227551421082013401) (2532362637831237526480028559360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((60554388002120707414438227551421082013401 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 2532362637831237526480028559360025000000) * (2532362637831237526480028559360025000000 : Int) = (60638971601995438504663227551421082013401 : Int) * 2532362637831237526480028559360025000000 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082F02U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (60638971601995438504663227551421082013401) (2532362637831237526480028559360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082F02LogArgument = N3.frac (60638971601995438504663227551421082013401) (2532362637831237526480028559360025000000) := rfl
  have hInt23 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60638971601995438504663227551421082013401 : Int) * 2532362637831237526480028559360025000000 = (60638971601995438504663227551421082013401 : Int) * 2532362637831237526480028559360025000000 := rfl
  have hBridge26 : ((q11EdgeS002G024082F02U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082F02AtanArgument_exact : q11EdgeS002G024082F02U / q11EdgeS002G024082Y = q11EdgeS002G024082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G024082F02U = N3.frac (246078012024887561701) (50322585762570245000) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (246078012024887561701 : Int) * 10064517152514049 * (9196934265000000000 : Int) = (246078012024887561701 : Int) * 50322585762570245000 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082F02U / q11EdgeS002G024082Y) = N3.frac (246078012024887561701) (9196934265000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082F02AtanArgument = N3.frac (246078012024887561701) (9196934265000000000) := rfl
  have hInt10 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246078012024887561701 : Int) * 9196934265000000000 = (246078012024887561701 : Int) * 9196934265000000000 := rfl
  have hBridge13 : (q11EdgeS002G024082F02U / q11EdgeS002G024082Y) = q11EdgeS002G024082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082F02LogK : Int := 5
def q11EdgeS002G024082F02LogDown : Rat := ((411382471061 : Rat) / 549755813888)
def q11EdgeS002G024082F02LogUp : Rat := ((822764942123 : Rat) / 1099511627776)
def q11EdgeS002G024082F02LogY : Rat := ((-138373342827 : Rat) / 961138284949)
theorem q11EdgeS002G024082F02LogK_exact : logRed q11EdgeS002G024082F02LogArgument = q11EdgeS002G024082F02LogK := by
  have hBridge1 : q11EdgeS002G024082F02LogArgument = N3.frac (60638971601995438504663227551421082013401) (2532362637831237526480028559360025000000) := rfl
  have hInt2 : (2532362637831237526480028559360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (578338484169123627616947647211068546601 : Int) * 60638971601995438504663227551421082013401 + (-13848668588755933026835898696915651454875 : Int) * 2532362637831237526480028559360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082F02LogArgument.num = (60638971601995438504663227551421082013401 : Int) ∧ q11EdgeS002G024082F02LogArgument.den = (2532362637831237526480028559360025000000 : Nat) := N3.canonical hInt2 (578338484169123627616947647211068546601) (-13848668588755933026835898696915651454875) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 60638971601995438504663227551421082013401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (60638971601995438504663227551421082013401 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 60638971601995438504663227551421082013401 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2532362637831237526480028559360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2532362637831237526480028559360025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2532362637831237526480028559360025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (81035604410599600847360913899520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60638971601995438504663227551421082013401 : Int) * 1 * (81035604410599600847360913899520800000000 : Int) = (60638971601995438504663227551421082013401 : Int) * 2532362637831237526480028559360025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082F02LogArgument / pow2z (5 : Int)) = N3.frac (60638971601995438504663227551421082013401) (81035604410599600847360913899520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (81035604410599600847360913899520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81035604410599600847360913899520799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (60638971601995438504663227551421082013401 : Int) * 3 ≤ (4 : Int) * 81035604410599600847360913899520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142225502836412087875453972943819953959797 rfl
  have hBridge42 : (q11EdgeS002G024082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (81035604410599600847360913899520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81035604410599600847360913899520799999999 rfl
  have hInt45 : (2 : Int) * 81035604410599600847360913899520800000000 ≤ (60638971601995438504663227551421082013401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19845705984787113819267854855221646040203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 130 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G024082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 60638971601995438504663227551421082013401 : Int) - (Nat.log2 2532362637831237526480028559360025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G024082F02LogDown_exact : rdn (q11EdgeS002G024082F02LogArgument / pow2z q11EdgeS002G024082F02LogK) = q11EdgeS002G024082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G024082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F02LogArgument = N3.frac (60638971601995438504663227551421082013401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81035604410599600847360913899520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60638971601995438504663227551421082013401 : Int) * 1 * (81035604410599600847360913899520800000000 : Int) = (60638971601995438504663227551421082013401 : Int) * 2532362637831237526480028559360025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F02LogArgument / pow2z q11EdgeS002G024082F02LogK) = N3.frac (60638971601995438504663227551421082013401) (81035604410599600847360913899520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81035604410599600847360913899520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822764942122 : Int) * 81035604410599600847360913899520800000000 ≤ (60638971601995438504663227551421082013401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64374485493968210768628291022591355826176 rfl
  have hInt18 : (60638971601995438504663227551421082013401 : Int) * 1099511627776 < ((822764942122 : Int)+1) * 81035604410599600847360913899520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16661118916631390078732622876929444173823 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082F02LogArgument / pow2z q11EdgeS002G024082F02LogK)) = N3.frac (822764942122) 1099511627776 := root129_rdn_cert (822764942122 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082F02LogDown = N3.frac (411382471061) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822764942122 : Int) * 549755813888 = (411382471061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082F02LogArgument / pow2z q11EdgeS002G024082F02LogK)) = q11EdgeS002G024082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082F02LogUp_exact : rup (q11EdgeS002G024082F02LogArgument / pow2z q11EdgeS002G024082F02LogK) = q11EdgeS002G024082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G024082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F02LogArgument = N3.frac (60638971601995438504663227551421082013401) (2532362637831237526480028559360025000000) := rfl
  have hInt10 : (2532362637831237526480028559360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81035604410599600847360913899520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60638971601995438504663227551421082013401 : Int) * 1 * (81035604410599600847360913899520800000000 : Int) = (60638971601995438504663227551421082013401 : Int) * 2532362637831237526480028559360025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F02LogArgument / pow2z q11EdgeS002G024082F02LogK) = N3.frac (60638971601995438504663227551421082013401) (81035604410599600847360913899520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81035604410599600847360913899520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822764942123 : Int)-1) * 81035604410599600847360913899520800000000 < (60638971601995438504663227551421082013401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64374485493968210768628291022591355826175 rfl
  have hInt18 : (60638971601995438504663227551421082013401 : Int) * 1099511627776 ≤ (822764942123 : Int) * 81035604410599600847360913899520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16661118916631390078732622876929444173824 rfl
  have hBridge19 : (rup (q11EdgeS002G024082F02LogArgument / pow2z q11EdgeS002G024082F02LogK)) = N3.frac (822764942123) 1099511627776 := root129_rup_cert (822764942123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082F02LogUp = N3.frac (822764942123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822764942123 : Int) * 1099511627776 = (822764942123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082F02LogArgument / pow2z q11EdgeS002G024082F02LogK)) = q11EdgeS002G024082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082F02LogY_exact : logCoordinate q11EdgeS002G024082F02LogDown = q11EdgeS002G024082F02LogY := by
  have hBridge1 : q11EdgeS002G024082F02LogDown = N3.frac (411382471061) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((411382471061 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-138373342827 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082F02LogDown - (1 : Rat)) = N3.frac (-138373342827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((411382471061 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (961138284949 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082F02LogDown + (1 : Rat)) = N3.frac (961138284949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-138373342827 : Int) * 549755813888 * (961138284949 : Int) = (-138373342827 : Int) * 549755813888 * (961138284949 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082F02LogDown - (1 : Rat)) / (q11EdgeS002G024082F02LogDown + (1 : Rat))) = N3.frac (-138373342827) (961138284949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082F02LogDown = ((q11EdgeS002G024082F02LogDown - (1 : Rat)) / (q11EdgeS002G024082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082F02LogDown = N3.frac (-138373342827) (961138284949) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt23 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-138373342827 : Int) * 961138284949 = (-138373342827 : Int) * 961138284949 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082F02LogDown = q11EdgeS002G024082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082F02LogH0 : Rat := ((260823856604554368934291630440448682583067809455637747730733796900384553462205166083156482614594231494906941689112341897772 : Rat) / 259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385)
def q11EdgeS002G024082F02LogH1 : Rat := ((283919769353826132346539688210133781696473093088031046282954958319040231345015193047591863542206209 : Rat) / 841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155)
def q11EdgeS002G024082F02LogH2 : Rat := ((61615843097190764188761129176566111334343806155958292756857348223517350752 : Rat) / 303512086575665670165642992167625272927732599256129451357848592301169953385)
def q11EdgeS002G024082F02LogH3 : Rat := ((9541098860536771437270894387816185445626117910535 : Rat) / 65710418390360082353066675261954217921386262140477)
def q11EdgeS002G024082F02LogH4 : Rat := ((10333979468787822570425972 : Rat) / 91454893476675806873327499)
def q11EdgeS002G024082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082F02LogP1 : Rat := ((19147182005118472351929 : Rat) / 923786802794705119932601)
def q11EdgeS002G024082F02LogP2 : Rat := ((366614578737132643394903987373461588830021041 : Rat) / 853382057017663407182684094311093739238782625201)
def q11EdgeS002G024082F02LogP3 : Rat := ((7019636064809715466303435394648526070722161993713400953129826938089 : Rat) / 788343082014716026404267512123702007604500257808128445085321018964077801)
def q11EdgeS002G024082F02LogP4 : Rat := ((134406249342605230519858959321236586619881252664635881376016233101024630779481144502723681 : Rat) / 728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401)
def q11EdgeS002G024082F02LogP5 : Rat := ((2573500918788197374102294312817473087927963332110675712074046768170844649470611982327559514074106788634474330649 : Rat) / 672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001)
def q11EdgeS002G024082F02LogP6 : Rat := ((49275290482377227874339982863108722241020529136102856695896772986388032581220175907268894529759596699097425234486384231487565038971921 : Rat) / 621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601)
theorem q11EdgeS002G024082F02LogH6_exact : hsum (q11EdgeS002G024082F02LogY ^ 2) 6 0 = q11EdgeS002G024082F02LogH6 := by
  have hBridge1 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt2 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge6 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge8 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082F02LogH5_exact : hsum (q11EdgeS002G024082F02LogY ^ 2) 5 1 = q11EdgeS002G024082F02LogH5 := by
  have hBridge1 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt2 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge6 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge8 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19147182005118472351929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 923786802794705119932601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH6)) = q11EdgeS002G024082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 5 0 q11EdgeS002G024082F02LogH6 q11EdgeS002G024082F02LogH5 q11EdgeS002G024082F02LogH6_exact hBridge32
theorem q11EdgeS002G024082F02LogH4_exact : hsum (q11EdgeS002G024082F02LogY ^ 2) 4 2 = q11EdgeS002G024082F02LogH4 := by
  have hBridge1 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt2 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge6 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge8 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F02LogH4 = N3.frac (10333979468787822570425972) (91454893476675806873327499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10161654830741756319258611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19147182005118472351929 : Int) * (1 : Int) * (10161654830741756319258611 : Int) = (19147182005118472351929 : Int) * 923786802794705119932601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH5) = N3.frac (19147182005118472351929) (10161654830741756319258611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10161654830741756319258611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91454893476675806873327499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10161654830741756319258611 + (19147182005118472351929 : Int) * 9) * (91454893476675806873327499 : Int) = (10333979468787822570425972 : Int) * 9 * 10161654830741756319258611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH5)) = N3.frac (10333979468787822570425972) (91454893476675806873327499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91454893476675806873327499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91454893476675806873327499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10333979468787822570425972 : Int) * 91454893476675806873327499 = (10333979468787822570425972 : Int) * 91454893476675806873327499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH5)) = q11EdgeS002G024082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 4 1 q11EdgeS002G024082F02LogH5 q11EdgeS002G024082F02LogH4 q11EdgeS002G024082F02LogH5_exact hBridge32
theorem q11EdgeS002G024082F02LogH3_exact : hsum (q11EdgeS002G024082F02LogY ^ 2) 3 3 = q11EdgeS002G024082F02LogH3 := by
  have hBridge1 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt2 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge6 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge8 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F02LogH3 = N3.frac (9541098860536771437270894387816185445626117910535) (65710418390360082353066675261954217921386262140477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F02LogH4 = N3.frac (10333979468787822570425972) (91454893476675806873327499) := rfl
  have hInt19 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91454893476675806873327499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9387202627194297479009525037422031131626608877211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19147182005118472351929 : Int) * (10333979468787822570425972 : Int) * (9387202627194297479009525037422031131626608877211 : Int) = (21985176191781994037338478627736330571358433332 : Int) * 923786802794705119932601 * 91454893476675806873327499 := rfl
  have hBridge23 : ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH4) = N3.frac (21985176191781994037338478627736330571358433332) (9387202627194297479009525037422031131626608877211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9387202627194297479009525037422031131626608877211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65710418390360082353066675261954217921386262140477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9387202627194297479009525037422031131626608877211 + (21985176191781994037338478627736330571358433332 : Int) * 7) * (65710418390360082353066675261954217921386262140477 : Int) = (9541098860536771437270894387816185445626117910535 : Int) * 7 * 9387202627194297479009525037422031131626608877211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH4)) = N3.frac (9541098860536771437270894387816185445626117910535) (65710418390360082353066675261954217921386262140477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65710418390360082353066675261954217921386262140477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65710418390360082353066675261954217921386262140477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9541098860536771437270894387816185445626117910535 : Int) * 65710418390360082353066675261954217921386262140477 = (9541098860536771437270894387816185445626117910535 : Int) * 65710418390360082353066675261954217921386262140477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH4)) = q11EdgeS002G024082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 3 2 q11EdgeS002G024082F02LogH4 q11EdgeS002G024082F02LogH3 q11EdgeS002G024082F02LogH4_exact hBridge32
theorem q11EdgeS002G024082F02LogH2_exact : hsum (q11EdgeS002G024082F02LogY ^ 2) 2 4 = q11EdgeS002G024082F02LogH2 := by
  have hBridge1 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt2 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge6 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge8 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F02LogH2 = N3.frac (61615843097190764188761129176566111334343806155958292756857348223517350752) (303512086575665670165642992167625272927732599256129451357848592301169953385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F02LogH3 = N3.frac (9541098860536771437270894387816185445626117910535) (65710418390360082353066675261954217921386262140477) := rfl
  have hInt19 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65710418390360082353066675261954217921386262140477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60702417315133134033128598433525054585546519851225890271569718460233990677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19147182005118472351929 : Int) * (9541098860536771437270894387816185445626117910535 : Int) * (60702417315133134033128598433525054585546519851225890271569718460233990677 : Int) = (182685156411526031126506148608211349759457260946480497057525952656672015 : Int) * 923786802794705119932601 * 65710418390360082353066675261954217921386262140477 := rfl
  have hBridge23 : ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH3) = N3.frac (182685156411526031126506148608211349759457260946480497057525952656672015) (60702417315133134033128598433525054585546519851225890271569718460233990677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60702417315133134033128598433525054585546519851225890271569718460233990677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (303512086575665670165642992167625272927732599256129451357848592301169953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60702417315133134033128598433525054585546519851225890271569718460233990677 + (182685156411526031126506148608211349759457260946480497057525952656672015 : Int) * 5) * (303512086575665670165642992167625272927732599256129451357848592301169953385 : Int) = (61615843097190764188761129176566111334343806155958292756857348223517350752 : Int) * 5 * 60702417315133134033128598433525054585546519851225890271569718460233990677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH3)) = N3.frac (61615843097190764188761129176566111334343806155958292756857348223517350752) (303512086575665670165642992167625272927732599256129451357848592301169953385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (303512086575665670165642992167625272927732599256129451357848592301169953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303512086575665670165642992167625272927732599256129451357848592301169953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61615843097190764188761129176566111334343806155958292756857348223517350752 : Int) * 303512086575665670165642992167625272927732599256129451357848592301169953385 = (61615843097190764188761129176566111334343806155958292756857348223517350752 : Int) * 303512086575665670165642992167625272927732599256129451357848592301169953385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH3)) = q11EdgeS002G024082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 2 3 q11EdgeS002G024082F02LogH3 q11EdgeS002G024082F02LogH2 q11EdgeS002G024082F02LogH3_exact hBridge32
theorem q11EdgeS002G024082F02LogH1_exact : hsum (q11EdgeS002G024082F02LogY ^ 2) 1 5 = q11EdgeS002G024082F02LogH1 := by
  have hBridge1 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt2 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge6 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge8 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F02LogH1 = N3.frac (283919769353826132346539688210133781696473093088031046282954958319040231345015193047591863542206209) (841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F02LogH2 = N3.frac (61615843097190764188761129176566111334343806155958292756857348223517350752) (303512086575665670165642992167625272927732599256129451357848592301169953385) := rfl
  have hInt19 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303512086575665670165642992167625272927732599256129451357848592301169953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (280380460067283929626614514373996042276524805585928115617579525601708971690482931442714277511804385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19147182005118472351929 : Int) * (61615843097190764188761129176566111334343806155958292756857348223517350752 : Int) * (280380460067283929626614514373996042276524805585928115617579525601708971690482931442714277511804385 : Int) = (1179769762180734239975057945379246473316095834034310221791810905777086551510753868292528676800608 : Int) * 923786802794705119932601 * 303512086575665670165642992167625272927732599256129451357848592301169953385 := rfl
  have hBridge23 : ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH2) = N3.frac (1179769762180734239975057945379246473316095834034310221791810905777086551510753868292528676800608) (280380460067283929626614514373996042276524805585928115617579525601708971690482931442714277511804385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (280380460067283929626614514373996042276524805585928115617579525601708971690482931442714277511804385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 280380460067283929626614514373996042276524805585928115617579525601708971690482931442714277511804385 + (1179769762180734239975057945379246473316095834034310221791810905777086551510753868292528676800608 : Int) * 3) * (841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155 : Int) = (283919769353826132346539688210133781696473093088031046282954958319040231345015193047591863542206209 : Int) * 3 * 280380460067283929626614514373996042276524805585928115617579525601708971690482931442714277511804385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH2)) = N3.frac (283919769353826132346539688210133781696473093088031046282954958319040231345015193047591863542206209) (841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283919769353826132346539688210133781696473093088031046282954958319040231345015193047591863542206209 : Int) * 841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155 = (283919769353826132346539688210133781696473093088031046282954958319040231345015193047591863542206209 : Int) * 841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH2)) = q11EdgeS002G024082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 1 4 q11EdgeS002G024082F02LogH2 q11EdgeS002G024082F02LogH1 q11EdgeS002G024082F02LogH2_exact hBridge32
theorem q11EdgeS002G024082F02LogH0_exact : hsum (q11EdgeS002G024082F02LogY ^ 2) 0 6 = q11EdgeS002G024082F02LogH0 := by
  have hBridge1 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt2 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge6 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge8 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082F02LogH0 = N3.frac (260823856604554368934291630440448682583067809455637747730733796900384553462205166083156482614594231494906941689112341897772) (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082F02LogH1 = N3.frac (283919769353826132346539688210133781696473093088031046282954958319040231345015193047591863542206209) (841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155) := rfl
  have hInt19 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19147182005118472351929 : Int) * (283919769353826132346539688210133781696473093088031046282954958319040231345015193047591863542206209 : Int) * (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 : Int) = (1812087832889655613999633380196473461356101627143718049737573902548254831205446903773956085056777486755866081179245642387 : Int) * 923786802794705119932601 * 841141380201851788879843543121988126829574416757784346852738576805126915071448794328142832535413155 := rfl
  have hBridge23 : ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH1) = N3.frac (1812087832889655613999633380196473461356101627143718049737573902548254831205446903773956085056777486755866081179245642387) (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 + (1812087832889655613999633380196473461356101627143718049737573902548254831205446903773956085056777486755866081179245642387 : Int) * 1) * (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 : Int) = (260823856604554368934291630440448682583067809455637747730733796900384553462205166083156482614594231494906941689112341897772 : Int) * 1 * 259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH1)) = N3.frac (260823856604554368934291630440448682583067809455637747730733796900384553462205166083156482614594231494906941689112341897772) (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260823856604554368934291630440448682583067809455637747730733796900384553462205166083156482614594231494906941689112341897772 : Int) * 259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 = (260823856604554368934291630440448682583067809455637747730733796900384553462205166083156482614594231494906941689112341897772 : Int) * 259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082F02LogY ^ 2) * q11EdgeS002G024082F02LogH1)) = q11EdgeS002G024082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 0 5 q11EdgeS002G024082F02LogH1 q11EdgeS002G024082F02LogH0 q11EdgeS002G024082F02LogH1_exact hBridge32
theorem q11EdgeS002G024082F02LogP0_exact : (q11EdgeS002G024082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082F02LogP0 := by
  have hBridge1 : q11EdgeS002G024082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082F02LogP1_exact : (q11EdgeS002G024082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082F02LogP1 := by
  have hBridge1 : q11EdgeS002G024082F02LogP1 = N3.frac (19147182005118472351929) (923786802794705119932601) := rfl
  have hBridge2 : q11EdgeS002G024082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt4 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge8 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge10 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19147182005118472351929 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 1 * 923786802794705119932601 := rfl
  have hBridge15 : (q11EdgeS002G024082F02LogP0 * (q11EdgeS002G024082F02LogY ^ 2)) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19147182005118472351929 : Int) * 923786802794705119932601 = (19147182005118472351929 : Int) * 923786802794705119932601 := rfl
  have hBridge19 : (q11EdgeS002G024082F02LogP0 * (q11EdgeS002G024082F02LogY ^ 2)) = q11EdgeS002G024082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 0 q11EdgeS002G024082F02LogP0 q11EdgeS002G024082F02LogP1 q11EdgeS002G024082F02LogP0_exact hBridge19
theorem q11EdgeS002G024082F02LogP2_exact : (q11EdgeS002G024082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082F02LogP2 := by
  have hBridge1 : q11EdgeS002G024082F02LogP2 = N3.frac (366614578737132643394903987373461588830021041) (853382057017663407182684094311093739238782625201) := rfl
  have hBridge2 : q11EdgeS002G024082F02LogP1 = N3.frac (19147182005118472351929) (923786802794705119932601) := rfl
  have hBridge3 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt4 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge8 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge10 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge9.trans hBridge8
  have hInt11 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (853382057017663407182684094311093739238782625201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19147182005118472351929 : Int) * (19147182005118472351929 : Int) * (853382057017663407182684094311093739238782625201 : Int) = (366614578737132643394903987373461588830021041 : Int) * 923786802794705119932601 * 923786802794705119932601 := rfl
  have hBridge15 : (q11EdgeS002G024082F02LogP1 * (q11EdgeS002G024082F02LogY ^ 2)) = N3.frac (366614578737132643394903987373461588830021041) (853382057017663407182684094311093739238782625201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853382057017663407182684094311093739238782625201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (853382057017663407182684094311093739238782625201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366614578737132643394903987373461588830021041 : Int) * 853382057017663407182684094311093739238782625201 = (366614578737132643394903987373461588830021041 : Int) * 853382057017663407182684094311093739238782625201 := rfl
  have hBridge19 : (q11EdgeS002G024082F02LogP1 * (q11EdgeS002G024082F02LogY ^ 2)) = q11EdgeS002G024082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 1 q11EdgeS002G024082F02LogP1 q11EdgeS002G024082F02LogP2 q11EdgeS002G024082F02LogP1_exact hBridge19
theorem q11EdgeS002G024082F02LogP3_exact : (q11EdgeS002G024082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082F02LogP3 := by
  have hBridge1 : q11EdgeS002G024082F02LogP3 = N3.frac (7019636064809715466303435394648526070722161993713400953129826938089) (788343082014716026404267512123702007604500257808128445085321018964077801) := rfl
  have hBridge2 : q11EdgeS002G024082F02LogP2 = N3.frac (366614578737132643394903987373461588830021041) (853382057017663407182684094311093739238782625201) := rfl
  have hBridge3 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt4 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge8 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge10 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge9.trans hBridge8
  have hInt11 : (853382057017663407182684094311093739238782625201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (788343082014716026404267512123702007604500257808128445085321018964077801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (366614578737132643394903987373461588830021041 : Int) * (19147182005118472351929 : Int) * (788343082014716026404267512123702007604500257808128445085321018964077801 : Int) = (7019636064809715466303435394648526070722161993713400953129826938089 : Int) * 853382057017663407182684094311093739238782625201 * 923786802794705119932601 := rfl
  have hBridge15 : (q11EdgeS002G024082F02LogP2 * (q11EdgeS002G024082F02LogY ^ 2)) = N3.frac (7019636064809715466303435394648526070722161993713400953129826938089) (788343082014716026404267512123702007604500257808128445085321018964077801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (788343082014716026404267512123702007604500257808128445085321018964077801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (788343082014716026404267512123702007604500257808128445085321018964077801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7019636064809715466303435394648526070722161993713400953129826938089 : Int) * 788343082014716026404267512123702007604500257808128445085321018964077801 = (7019636064809715466303435394648526070722161993713400953129826938089 : Int) * 788343082014716026404267512123702007604500257808128445085321018964077801 := rfl
  have hBridge19 : (q11EdgeS002G024082F02LogP2 * (q11EdgeS002G024082F02LogY ^ 2)) = q11EdgeS002G024082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 2 q11EdgeS002G024082F02LogP2 q11EdgeS002G024082F02LogP3 q11EdgeS002G024082F02LogP2_exact hBridge19
theorem q11EdgeS002G024082F02LogP4_exact : (q11EdgeS002G024082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082F02LogP4 := by
  have hBridge1 : q11EdgeS002G024082F02LogP4 = N3.frac (134406249342605230519858959321236586619881252664635881376016233101024630779481144502723681) (728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401) := rfl
  have hBridge2 : q11EdgeS002G024082F02LogP3 = N3.frac (7019636064809715466303435394648526070722161993713400953129826938089) (788343082014716026404267512123702007604500257808128445085321018964077801) := rfl
  have hBridge3 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt4 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge8 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge10 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge9.trans hBridge8
  have hInt11 : (788343082014716026404267512123702007604500257808128445085321018964077801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7019636064809715466303435394648526070722161993713400953129826938089 : Int) * (19147182005118472351929 : Int) * (728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401 : Int) = (134406249342605230519858959321236586619881252664635881376016233101024630779481144502723681 : Int) * 788343082014716026404267512123702007604500257808128445085321018964077801 * 923786802794705119932601 := rfl
  have hBridge15 : (q11EdgeS002G024082F02LogP3 * (q11EdgeS002G024082F02LogY ^ 2)) = N3.frac (134406249342605230519858959321236586619881252664635881376016233101024630779481144502723681) (728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134406249342605230519858959321236586619881252664635881376016233101024630779481144502723681 : Int) * 728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401 = (134406249342605230519858959321236586619881252664635881376016233101024630779481144502723681 : Int) * 728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401 := rfl
  have hBridge19 : (q11EdgeS002G024082F02LogP3 * (q11EdgeS002G024082F02LogY ^ 2)) = q11EdgeS002G024082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 3 q11EdgeS002G024082F02LogP3 q11EdgeS002G024082F02LogP4 q11EdgeS002G024082F02LogP3_exact hBridge19
theorem q11EdgeS002G024082F02LogP5_exact : (q11EdgeS002G024082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082F02LogP5 := by
  have hBridge1 : q11EdgeS002G024082F02LogP5 = N3.frac (2573500918788197374102294312817473087927963332110675712074046768170844649470611982327559514074106788634474330649) (672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001) := rfl
  have hBridge2 : q11EdgeS002G024082F02LogP4 = N3.frac (134406249342605230519858959321236586619881252664635881376016233101024630779481144502723681) (728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401) := rfl
  have hBridge3 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt4 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge8 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge10 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge9.trans hBridge8
  have hInt11 : (728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134406249342605230519858959321236586619881252664635881376016233101024630779481144502723681 : Int) * (19147182005118472351929 : Int) * (672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001 : Int) = (2573500918788197374102294312817473087927963332110675712074046768170844649470611982327559514074106788634474330649 : Int) * 728260935239698518510687050322067642276687806716696404201505261303140186209046575175881240290401 * 923786802794705119932601 := rfl
  have hBridge15 : (q11EdgeS002G024082F02LogP4 * (q11EdgeS002G024082F02LogY ^ 2)) = N3.frac (2573500918788197374102294312817473087927963332110675712074046768170844649470611982327559514074106788634474330649) (672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2573500918788197374102294312817473087927963332110675712074046768170844649470611982327559514074106788634474330649 : Int) * 672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001 = (2573500918788197374102294312817473087927963332110675712074046768170844649470611982327559514074106788634474330649 : Int) * 672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001 := rfl
  have hBridge19 : (q11EdgeS002G024082F02LogP4 * (q11EdgeS002G024082F02LogY ^ 2)) = q11EdgeS002G024082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 4 q11EdgeS002G024082F02LogP4 q11EdgeS002G024082F02LogP5 q11EdgeS002G024082F02LogP4_exact hBridge19
theorem q11EdgeS002G024082F02LogP6_exact : (q11EdgeS002G024082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082F02LogP6 := by
  have hBridge1 : q11EdgeS002G024082F02LogP6 = N3.frac (49275290482377227874339982863108722241020529136102856695896772986388032581220175907268894529759596699097425234486384231487565038971921) (621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601) := rfl
  have hBridge2 : q11EdgeS002G024082F02LogP5 = N3.frac (2573500918788197374102294312817473087927963332110675712074046768170844649470611982327559514074106788634474330649) (672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001) := rfl
  have hBridge3 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hInt4 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge8 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge10 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge9.trans hBridge8
  have hInt11 : (672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2573500918788197374102294312817473087927963332110675712074046768170844649470611982327559514074106788634474330649 : Int) * (19147182005118472351929 : Int) * (621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601 : Int) = (49275290482377227874339982863108722241020529136102856695896772986388032581220175907268894529759596699097425234486384231487565038971921 : Int) * 672757840965362891741018174182473270446004435918166310859730449345029347093505764102292276700097283138054741838787263001 * 923786802794705119932601 := rfl
  have hBridge15 : (q11EdgeS002G024082F02LogP5 * (q11EdgeS002G024082F02LogY ^ 2)) = N3.frac (49275290482377227874339982863108722241020529136102856695896772986388032581220175907268894529759596699097425234486384231487565038971921) (621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49275290482377227874339982863108722241020529136102856695896772986388032581220175907268894529759596699097425234486384231487565038971921 : Int) * 621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601 = (49275290482377227874339982863108722241020529136102856695896772986388032581220175907268894529759596699097425234486384231487565038971921 : Int) * 621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601 := rfl
  have hBridge19 : (q11EdgeS002G024082F02LogP5 * (q11EdgeS002G024082F02LogY ^ 2)) = q11EdgeS002G024082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02LogY ^ 2) 5 q11EdgeS002G024082F02LogP5 q11EdgeS002G024082F02LogP6 q11EdgeS002G024082F02LogP5_exact hBridge19
def q11EdgeS002G024082F02LogPositive : QI := ⟨((3491812607581 : Rat) / 1099511627776), ((1745906303817 : Rat) / 549755813888)⟩
theorem q11EdgeS002G024082F02LogPositive_exact : logPos q11EdgeS002G024082F02LogArgument q11EdgeS002G024082F02LogK = q11EdgeS002G024082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082F02LogArgument q11EdgeS002G024082F02LogK q11EdgeS002G024082F02LogDown q11EdgeS002G024082F02LogUp q11EdgeS002G024082F02LogY q11EdgeS002G024082F02LogH0 q11EdgeS002G024082F02LogP6 q11EdgeS002G024082F02LogPositive
    q11EdgeS002G024082F02LogDown_exact q11EdgeS002G024082F02LogUp_exact q11EdgeS002G024082F02LogY_exact q11EdgeS002G024082F02LogH0_exact q11EdgeS002G024082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F02LogDown = N3.frac (411382471061) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G024082F02LogUp = N3.frac (822764942123) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082F02LogY = N3.frac (-138373342827) (961138284949) := rfl
  have hBridge7 : q11EdgeS002G024082F02LogH0 = N3.frac (260823856604554368934291630440448682583067809455637747730733796900384553462205166083156482614594231494906941689112341897772) (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385) := rfl
  have hBridge8 : q11EdgeS002G024082F02LogP6 = N3.frac (49275290482377227874339982863108722241020529136102856695896772986388032581220175907268894529759596699097425234486384231487565038971921) (621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (411382471061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411382471060 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (961138284949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961138284948 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-138373342827 : Int) * 1 < (0 : Int) * 961138284949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138373342826 rfl
  have hBridge16 : q11EdgeS002G024082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G024082F02LogY) = N3.frac (138373342827) (961138284949) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138373342827) (961138284949))
  have hInt18 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-138373342827 : Int) * (260823856604554368934291630440448682583067809455637747730733796900384553462205166083156482614594231494906941689112341897772 : Int) * (248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365 : Int) = (-36091068927402289862105374415332994562767345903192874314666968962772301784361025233835084759116712908141358946809640538737240743481444 : Int) * 961138284949 * 259011768771664713320291997060252209121711707828494029680996222997836298630999719179382526529537454008151075607933096255385 := rfl
  have hBridge22 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0) = N3.frac (-36091068927402289862105374415332994562767345903192874314666968962772301784361025233835084759116712908141358946809640538737240743481444) (248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36091068927402289862105374415332994562767345903192874314666968962772301784361025233835084759116712908141358946809640538737240743481444 : Int) * (248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365 : Int) = (-72182137854804579724210748830665989125534691806385748629333937925544603568722050467670169518233425816282717893619281077474481486962888 : Int) * 1 * 248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0)) = N3.frac (-72182137854804579724210748830665989125534691806385748629333937925544603568722050467670169518233425816282717893619281077474481486962888) (248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (597332849172944371156282884116052520145612711480737281374757698087483702856314986103305856112352609888179541312424238586718108810267078916226497576253509349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138373342827 : Int) * (49275290482377227874339982863108722241020529136102856695896772986388032581220175907268894529759596699097425234486384231487565038971921 : Int) * (597332849172944371156282884116052520145612711480737281374757698087483702856314986103305856112352609888179541312424238586718108810267078916226497576253509349 : Int) = (6818386662817994354593946925070248233630653400494902732315376652648463836811225122785764504039729627937465583444585308527275765325121240159760667 : Int) * 961138284949 * 621484814960461279220883818353274310451205989899516682825336677657758553876418180918683499678930663314285732714780798639367413754488842380995601 := rfl
  have hBridge32 : ((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) = N3.frac (6818386662817994354593946925070248233630653400494902732315376652648463836811225122785764504039729627937465583444585308527275765325121240159760667) (597332849172944371156282884116052520145612711480737281374757698087483702856314986103305856112352609888179541312424238586718108810267078916226497576253509349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (961138284949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-138373342827 : Int) * (-138373342827 : Int) * (923786802794705119932601 : Int) = (19147182005118472351929 : Int) * 961138284949 * 961138284949 := rfl
  have hBridge37 : (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) = N3.frac (19147182005118472351929) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G024082F02LogY ^ 2) = (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogY) := pow_two q11EdgeS002G024082F02LogY
  have hBridge39 : (q11EdgeS002G024082F02LogY ^ 2) = N3.frac (19147182005118472351929) (923786802794705119932601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 923786802794705119932601 - (19147182005118472351929 : Int) * 1) * (923786802794705119932601 : Int) = (904639620789586647580672 : Int) * 1 * 923786802794705119932601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2)) = N3.frac (904639620789586647580672) (923786802794705119932601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (597332849172944371156282884116052520145612711480737281374757698087483702856314986103305856112352609888179541312424238586718108810267078916226497576253509349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (923786802794705119932601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (584952026296768182080224075447599014587205354970962766619675470138548130371314585784127821692961339365906788573674308795124259452834480766589789276343369728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (904639620789586647580672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6818386662817994354593946925070248233630653400494902732315376652648463836811225122785764504039729627937465583444585308527275765325121240159760667 : Int) * 923786802794705119932601 * (584952026296768182080224075447599014587205354970962766619675470138548130371314585784127821692961339365906788573674308795124259452834480766589789276343369728 : Int) = (6818386662817994354593946925070248233630653400494902732315376652648463836811225122785764504039729627937465583444585308527275765325121240159760667 : Int) * 597332849172944371156282884116052520145612711480737281374757698087483702856314986103305856112352609888179541312424238586718108810267078916226497576253509349 * (904639620789586647580672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2))) = N3.frac (6818386662817994354593946925070248233630653400494902732315376652648463836811225122785764504039729627937465583444585308527275765325121240159760667) (584952026296768182080224075447599014587205354970962766619675470138548130371314585784127821692961339365906788573674308795124259452834480766589789276343369728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (584952026296768182080224075447599014587205354970962766619675470138548130371314585784127821692961339365906788573674308795124259452834480766589789276343369728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (292476013148384091040112037723799507293602677485481383309837735069274065185657292892063910846480669682953394286837154397562129726417240383294894638171684864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6818386662817994354593946925070248233630653400494902732315376652648463836811225122785764504039729627937465583444585308527275765325121240159760667 : Int) * (292476013148384091040112037723799507293602677485481383309837735069274065185657292892063910846480669682953394286837154397562129726417240383294894638171684864 : Int) = (6818386662817994354593946925070248233630653400494902732315376652648463836811225122785764504039729627937465583444585308527275765325121240159760667 : Int) * 1 * 584952026296768182080224075447599014587205354970962766619675470138548130371314585784127821692961339365906788573674308795124259452834480766589789276343369728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2)))) = N3.frac (6818386662817994354593946925070248233630653400494902732315376652648463836811225122785764504039729627937465583444585308527275765325121240159760667) (292476013148384091040112037723799507293602677485481383309837735069274065185657292892063910846480669682953394286837154397562129726417240383294894638171684864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G024082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G024082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G024082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G024082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((822764942123 : Int) * 549755813888 - (411382471061 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G024082F02LogUp - q11EdgeS002G024082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822764942122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (411382471061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (822764942122 : Int) = (1 : Int) * 1099511627776 * (411382471061 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G024082F02LogUp - q11EdgeS002G024082F02LogDown) / q11EdgeS002G024082F02LogDown) = N3.frac (1) (822764942122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (292476013148384091040112037723799507293602677485481383309837735069274065185657292892063910846480669682953394286837154397562129726417240383294894638171684864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72182137854804579724210748830665989125534691806385748629333937925544603568722050467670169518233425816282717893619281077474481486962888 : Int) * 292476013148384091040112037723799507293602677485481383309837735069274065185657292892063910846480669682953394286837154397562129726417240383294894638171684864 - (6818386662817994354593946925070248233630653400494902732315376652648463836811225122785764504039729627937465583444585308527275765325121240159760667 : Int) * 248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365) * (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 : Int) = (-32649410911001120075160319786117649344966780054005700477461113285684676903014086179455960865022374805418644134728172209557152692433231270448383209138632907163 : Int) * 248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365 * 292476013148384091040112037723799507293602677485481383309837735069274065185657292892063910846480669682953394286837154397562129726417240383294894638171684864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2))))) = N3.frac (-32649410911001120075160319786117649344966780054005700477461113285684676903014086179455960865022374805418644134728172209557152692433231270448383209138632907163) (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G024082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32649410911001120075160319786117649344966780054005700477461113285684676903014086179455960865022374805418644134728172209557152692433231270448383209138632907163 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640) * (2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000 : Int) = (6820750571962157008376370545554646092482869193269742322187930867853243012703688116388389491916405397912633884969631517469066047066682132765154268334945356475699483512036113 : Int) * 112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2))))) + ((q11EdgeS002G024082F02LogK : Rat) * L2.lo)) = N3.frac (6820750571962157008376370545554646092482869193269742322187930867853243012703688116388389491916405397912633884969631517469066047066682132765154268334945356475699483512036113) (2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (292476013148384091040112037723799507293602677485481383309837735069274065185657292892063910846480669682953394286837154397562129726417240383294894638171684864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72182137854804579724210748830665989125534691806385748629333937925544603568722050467670169518233425816282717893619281077474481486962888 : Int) * 292476013148384091040112037723799507293602677485481383309837735069274065185657292892063910846480669682953394286837154397562129726417240383294894638171684864 + (6818386662817994354593946925070248233630653400494902732315376652648463836811225122785764504039729627937465583444585308527275765325121240159760667 : Int) * 248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365) * (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 : Int) = (-32649410905750962344790464133080310212662688914110097359080038181801836880474769025111317520477336137308052321216323710304822004867228931148039854215617193573 : Int) * 248946127218804778948327205374380958092630484461492528721078611349887131404057266697372343229418121535654290676298443673636073005700365 * 292476013148384091040112037723799507293602677485481383309837735069274065185657292892063910846480669682953394286837154397562129726417240383294894638171684864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2))))) = N3.frac (-32649410905750962344790464133080310212662688914110097359080038181801836880474769025111317520477336137308052321216323710304822004867228931148039854215617193573) (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822764942122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32649410905750962344790464133080310212662688914110097359080038181801836880474769025111317520477336137308052321216323710304822004867228931148039854215617193573 : Int) * 822764942122 + (1 : Int) * 112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640) * (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 : Int) = (-32649410905614102764007024521970988661175963582749714067000070619279549092750882990849342413638761526964981875506833985323474224014241407184474863591583524453 : Int) * 112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 * 822764942122 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2))))) + ((q11EdgeS002G024082F02LogUp - q11EdgeS002G024082F02LogDown) / q11EdgeS002G024082F02LogDown)) = N3.frac (-32649410905614102764007024521970988661175963582749714067000070619279549092750882990849342413638761526964981875506833985323474224014241407184474863591583524453) (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G024082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32649410905614102764007024521970988661175963582749714067000070619279549092750882990849342413638761526964981875506833985323474224014241407184474863591583524453 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640) * (2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000 : Int) = (6820750572064906209420764306034712393047502222136973700018459657765746817351794516470309563077027109019332594221050842599020647447029411083162985781661714096851267878233327 : Int) * 112603265062127875050443134523662810308037030831910332574287528001670515096478057763444605675895057827937056800432304443061419944670637547568534435696098672640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2))))) + ((q11EdgeS002G024082F02LogUp - q11EdgeS002G024082F02LogDown) / q11EdgeS002G024082F02LogDown)) + ((q11EdgeS002G024082F02LogK : Rat) * L2.hi)) = N3.frac (6820750572064906209420764306034712393047502222136973700018459657765746817351794516470309563077027109019332594221050842599020647447029411083162985781661714096851267878233327) (2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3491812607581 : Int) * 2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000 ≤ (6820750571962157008376370545554646092482869193269742322187930867853243012703688116388389491916405397912633884969631517469066047066682132765154268334945356475699483512036113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149880275576806068388159160950526332501655323665005147129275776761903933825293082789861401754162834919428469932235983877815456961476686685017203081804904521299892725874688 rfl
  have hInt115 : (6820750571962157008376370545554646092482869193269742322187930867853243012703688116388389491916405397912633884969631517469066047066682132765154268334945356475699483512036113 : Int) * 1099511627776 < ((3491812607581 : Int)+1) * 2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997856561087925435106926260109326464206204303713655676202319224490661738028307567300253300010803325433985241623861131506504228872847912534658517813887895478700107274125311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2))))) + ((q11EdgeS002G024082F02LogK : Rat) * L2.lo))) = N3.frac (3491812607581) 1099511627776 := root129_rdn_cert (3491812607581 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3491812607634 : Int)-1) * 2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000 < (6820750572064906209420764306034712393047502222136973700018459657765746817351794516470309563077027109019332594221050842599020647447029411083162985781661714096851267878233327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1441506062015630711179274600060310369595724324842631597414922576061071827553496467444828041068638723168128080994951385068416497181673822059032630704120860965747128902090751 rfl
  have hInt119 : (6820750572064906209420764306034712393047502222136973700018459657765746817351794516470309563077027109019332594221050842599020647447029411083162985781661714096851267878233327 : Int) * 1099511627776 ≤ (3491812607634 : Int) * 2147736836664731503495085421059852796707859627378660823331595001252565671853600650090114701764966160353413711556097115384319685834324599219675720895692800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706230774649100792315810820999542427112135302536029225916672425191493844300104182645286660696327437185285630561145730315903188652650777160643090191571939034252871097909248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2))))) + ((q11EdgeS002G024082F02LogUp - q11EdgeS002G024082F02LogDown) / q11EdgeS002G024082F02LogDown)) + ((q11EdgeS002G024082F02LogK : Rat) * L2.hi))) = N3.frac (3491812607634) 1099511627776 := root129_rup_cert (3491812607634 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G024082F02LogPositive.lo = N3.frac (3491812607581) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G024082F02LogPositive.hi = N3.frac (1745906303817) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3491812607581 : Int) * 1099511627776 = (3491812607581 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2))))) + ((q11EdgeS002G024082F02LogK : Rat) * L2.lo))) = q11EdgeS002G024082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3491812607634 : Int) * 549755813888 = (1745906303817 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G024082F02LogY * q11EdgeS002G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082F02LogY) * q11EdgeS002G024082F02LogP6) / ((1 : Rat) - (q11EdgeS002G024082F02LogY ^ 2))))) + ((q11EdgeS002G024082F02LogUp - q11EdgeS002G024082F02LogDown) / q11EdgeS002G024082F02LogDown)) + ((q11EdgeS002G024082F02LogK : Rat) * L2.hi))) = q11EdgeS002G024082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G024082F02LogValue : QI := ⟨((3491812607581 : Rat) / 1099511627776), ((1745906303817 : Rat) / 549755813888)⟩
theorem q11EdgeS002G024082F02LogValue_exact : logI q11EdgeS002G024082F02LogArgument = q11EdgeS002G024082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082F02LogArgument q11EdgeS002G024082F02LogK q11EdgeS002G024082F02LogPositive q11EdgeS002G024082F02LogValue q11EdgeS002G024082F02LogK_exact q11EdgeS002G024082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F02LogArgument = N3.frac (60638971601995438504663227551421082013401) (2532362637831237526480028559360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2532362637831237526480028559360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532362637831237526480028559360024999999 rfl
  have hInt7 : (0 : Int) * 2532362637831237526480028559360025000000 < (60638971601995438504663227551421082013401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60638971601995438504663227551421082013400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082F02LogPositive.lo = N3.frac (3491812607581) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G024082F02LogPositive.hi = N3.frac (1745906303817) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G024082F02LogValue.lo = N3.frac (3491812607581) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G024082F02LogValue.hi = N3.frac (1745906303817) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3491812607581 : Int) * 1099511627776 = (3491812607581 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G024082F02LogPositive.lo = q11EdgeS002G024082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1745906303817 : Int) * 549755813888 = (1745906303817 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G024082F02LogPositive.hi = q11EdgeS002G024082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082F02AtanMagnitude : Rat := ((246078012024887561701 : Rat) / 9196934265000000000)
def q11EdgeS002G024082F02AtanReduced : Rat := ((9196934265000000000 : Rat) / 246078012024887561701)
def q11EdgeS002G024082F02AtanRatio : Rat := ((9196934265000000000 : Rat) / 246078012024887561701)
def q11EdgeS002G024082F02AtanDown : Rat := ((20546606503 : Rat) / 549755813888)
def q11EdgeS002G024082F02AtanUp : Rat := ((41093213007 : Rat) / 1099511627776)
def q11EdgeS002G024082F02AtanIndex : Nat := 0
theorem q11EdgeS002G024082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082F02AtanArgument = q11EdgeS002G024082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082F02AtanArgument = N3.frac (246078012024887561701) (9196934265000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (0 : Int) * 9196934265000000000 ≤ (246078012024887561701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246078012024887561701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082F02AtanMagnitude = N3.frac (246078012024887561701) (9196934265000000000) := rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (246078012024887561701 : Int) * 9196934265000000000 = (246078012024887561701 : Int) * 9196934265000000000 := rfl
  have hBridge11 : q11EdgeS002G024082F02AtanArgument = q11EdgeS002G024082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082F02AtanMagnitude = q11EdgeS002G024082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G024082F02AtanMagnitude = N3.frac (246078012024887561701) (9196934265000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt5 : (1 : Int) * 9196934265000000000 < (246078012024887561701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236881077759887561700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9196934265000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9196934265000000000 * (246078012024887561701 : Int) = (9196934265000000000 : Int) * 1 * (246078012024887561701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082F02AtanMagnitude) = N3.frac (9196934265000000000) (246078012024887561701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082F02AtanReduced = N3.frac (9196934265000000000) (246078012024887561701) := rfl
  have hInt14 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9196934265000000000 : Int) * 246078012024887561701 = (9196934265000000000 : Int) * 246078012024887561701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082F02AtanMagnitude) = q11EdgeS002G024082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082F02AtanIndex_exact : atIdx q11EdgeS002G024082F02AtanReduced = q11EdgeS002G024082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G024082F02AtanReduced = N3.frac (9196934265000000000) (246078012024887561701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (246078012024887561701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246078012024887561700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9196934265000000000 : Int) * 8 < (1 : Int) * 246078012024887561701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172502537904887561700 rfl
  have hBridge13 : q11EdgeS002G024082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082F02AtanIndex]
theorem q11EdgeS002G024082F02AtanRatio_exact : (q11EdgeS002G024082F02AtanReduced - (q11EdgeS002G024082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082F02AtanReduced * ((q11EdgeS002G024082F02AtanIndex : Rat) / 4)) = q11EdgeS002G024082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G024082F02AtanReduced = N3.frac (9196934265000000000) (246078012024887561701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9196934265000000000 : Int) * 1 - (0 : Int) * 246078012024887561701) * (246078012024887561701 : Int) = (9196934265000000000 : Int) * 246078012024887561701 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082F02AtanReduced - ((q11EdgeS002G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (9196934265000000000) (246078012024887561701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9196934265000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 246078012024887561701 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082F02AtanReduced * ((q11EdgeS002G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082F02AtanReduced * ((q11EdgeS002G024082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9196934265000000000 : Int) * 1 * (246078012024887561701 : Int) = (9196934265000000000 : Int) * 246078012024887561701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082F02AtanReduced - ((q11EdgeS002G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082F02AtanReduced * ((q11EdgeS002G024082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9196934265000000000) (246078012024887561701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082F02AtanRatio = N3.frac (9196934265000000000) (246078012024887561701) := rfl
  have hInt35 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (246078012024887561701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9196934265000000000 : Int) * 246078012024887561701 = (9196934265000000000 : Int) * 246078012024887561701 := rfl
  have hBridge38 : ((q11EdgeS002G024082F02AtanReduced - ((q11EdgeS002G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082F02AtanReduced * ((q11EdgeS002G024082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082F02AtanDown_exact : rdn q11EdgeS002G024082F02AtanRatio = q11EdgeS002G024082F02AtanDown := by
  have hBridge1 : q11EdgeS002G024082F02AtanRatio = N3.frac (9196934265000000000) (246078012024887561701) := rfl
  have hInt2 : 0 < (246078012024887561701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41093213006 : Int) * 246078012024887561701 ≤ (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27286198460839316794 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 < ((41093213006 : Int)+1) * 246078012024887561701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218791813564048244906 rfl
  have hBridge5 : (rdn q11EdgeS002G024082F02AtanRatio) = N3.frac (41093213006) 1099511627776 := root129_rdn_cert (41093213006 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41093213006 : Int) * 549755813888 = (20546606503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082F02AtanRatio) = q11EdgeS002G024082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082F02AtanUp_exact : rup q11EdgeS002G024082F02AtanRatio = q11EdgeS002G024082F02AtanUp := by
  have hBridge1 : q11EdgeS002G024082F02AtanRatio = N3.frac (9196934265000000000) (246078012024887561701) := rfl
  have hInt2 : 0 < (246078012024887561701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41093213007 : Int)-1) * 246078012024887561701 < (9196934265000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27286198460839316793 rfl
  have hInt4 : (9196934265000000000 : Int) * 1099511627776 ≤ (41093213007 : Int) * 246078012024887561701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218791813564048244907 rfl
  have hBridge5 : (rup q11EdgeS002G024082F02AtanRatio) = N3.frac (41093213007) 1099511627776 := root129_rup_cert (41093213007 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082F02AtanUp = N3.frac (41093213007) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41093213007 : Int) * 1099511627776 = (41093213007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082F02AtanRatio) = q11EdgeS002G024082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082F02AtanH0 : Rat := ((8733723926681477516867465307951663371070170131517111718461177640361741250623350656977676682667835941265233887846499126837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G024082F02AtanH1 : Rat := ((9628904137656443114142541526082900161340238606241446132751834266374035768095816610264916079745147 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G024082F02AtanH2 : Rat := ((19112573398167254138762158554374021838307386901779432302027002908720903637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G024082F02AtanH3 : Rat := ((9033228105842411468209550937799479238932095463775 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G024082F02AtanH4 : Rat := ((3320746536591128133440903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G024082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082F02AtanP1 : Rat := ((422163038789121889009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G024082F02AtanP2 : Rat := ((178221631319665632655389854397132515002081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G024082F02AtanP3 : Rat := ((75238585455864582995231489577949439649057766393415190286027729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G024082F02AtanP4 : Rat := ((31762949870242821955166998283989605547636238466695966569831587044226090527434330561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G024082F02AtanP5 : Rat := ((13409143438128254516390586891694079032329907120664325503088852809418542815260802718620024388493658704049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G024082F02AtanP6 : Rat := ((5660844741399437560165076075990625051340279146450199322149021125953296841762690411302038217791691545378234781418881756897441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G024082F02AtanH6_exact : hsum (-q11EdgeS002G024082F02AtanDown ^ 2) 6 0 = q11EdgeS002G024082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge8 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (-422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082F02AtanH5_exact : hsum (-q11EdgeS002G024082F02AtanDown ^ 2) 5 1 = q11EdgeS002G024082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge8 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (-422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-422163038789121889009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH6)) = q11EdgeS002G024082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F02AtanDown ^ 2) 5 0 q11EdgeS002G024082F02AtanH6 q11EdgeS002G024082F02AtanH5 q11EdgeS002G024082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36ee0a886f49c186 : q11EdgeS002G024082F02AtanH4 = N3.frac (3320746536591128133440903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanH4_exact : hsum (-q11EdgeS002G024082F02AtanDown ^ 2) 4 2 = q11EdgeS002G024082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge8 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (-422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F02AtanH4 = N3.frac (3320746536591128133440903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36ee0a886f49c186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-422163038789121889009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-422163038789121889009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH5) = N3.frac (-422163038789121889009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-422163038789121889009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320746536591128133440903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH5)) = N3.frac (3320746536591128133440903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320746536591128133440903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320746536591128133440903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH5)) = q11EdgeS002G024082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F02AtanDown ^ 2) 4 1 q11EdgeS002G024082F02AtanH5 q11EdgeS002G024082F02AtanH4 q11EdgeS002G024082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e5f97d8e49e7994 : q11EdgeS002G024082F02AtanH3 = N3.frac (9033228105842411468209550937799479238932095463775) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanH3_exact : hsum (-q11EdgeS002G024082F02AtanDown ^ 2) 3 3 = q11EdgeS002G024082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge8 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (-422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F02AtanH3 = N3.frac (9033228105842411468209550937799479238932095463775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6e5f97d8e49e7994
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F02AtanH4 = N3.frac (3320746536591128133440903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36ee0a886f49c186
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-422163038789121889009 : Int) * (3320746536591128133440903 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1401896448935762596535566376074563598426735127 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH4) = N3.frac (-1401896448935762596535566376074563598426735127) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1401896448935762596535566376074563598426735127 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033228105842411468209550937799479238932095463775 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH4)) = N3.frac (9033228105842411468209550937799479238932095463775) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033228105842411468209550937799479238932095463775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033228105842411468209550937799479238932095463775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH4)) = q11EdgeS002G024082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F02AtanDown ^ 2) 3 2 q11EdgeS002G024082F02AtanH4 q11EdgeS002G024082F02AtanH3 q11EdgeS002G024082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bfa755ef3829edec : q11EdgeS002G024082F02AtanH2 = N3.frac (19112573398167254138762158554374021838307386901779432302027002908720903637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanH2_exact : hsum (-q11EdgeS002G024082F02AtanDown ^ 2) 2 4 = q11EdgeS002G024082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge8 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (-422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F02AtanH2 = N3.frac (19112573398167254138762158554374021838307386901779432302027002908720903637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bfa755ef3829edec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F02AtanH3 = N3.frac (9033228105842411468209550937799479238932095463775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6e5f97d8e49e7994
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-422163038789121889009 : Int) * (9033228105842411468209550937799479238932095463775 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3813495027237736001396939171578543177417433815375845776702847930148975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH3) = N3.frac (-3813495027237736001396939171578543177417433815375845776702847930148975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3813495027237736001396939171578543177417433815375845776702847930148975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19112573398167254138762158554374021838307386901779432302027002908720903637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH3)) = N3.frac (19112573398167254138762158554374021838307386901779432302027002908720903637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19112573398167254138762158554374021838307386901779432302027002908720903637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19112573398167254138762158554374021838307386901779432302027002908720903637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH3)) = q11EdgeS002G024082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F02AtanDown ^ 2) 2 3 q11EdgeS002G024082F02AtanH3 q11EdgeS002G024082F02AtanH2 q11EdgeS002G024082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f3368ffdde19da04 : q11EdgeS002G024082F02AtanH1 = N3.frac (9628904137656443114142541526082900161340238606241446132751834266374035768095816610264916079745147) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanH1_exact : hsum (-q11EdgeS002G024082F02AtanDown ^ 2) 1 5 = q11EdgeS002G024082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge8 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (-422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F02AtanH1 = N3.frac (9628904137656443114142541526082900161340238606241446132751834266374035768095816610264916079745147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f3368ffdde19da04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F02AtanH2 = N3.frac (19112573398167254138762158554374021838307386901779432302027002908720903637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bfa755ef3829edec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-422163038789121889009 : Int) * (19112573398167254138762158554374021838307386901779432302027002908720903637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8068622064850421663122812299258793214932187984858356657669862667619635328557746283994898425733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH2) = N3.frac (-8068622064850421663122812299258793214932187984858356657669862667619635328557746283994898425733) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8068622064850421663122812299258793214932187984858356657669862667619635328557746283994898425733 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628904137656443114142541526082900161340238606241446132751834266374035768095816610264916079745147 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH2)) = N3.frac (9628904137656443114142541526082900161340238606241446132751834266374035768095816610264916079745147) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628904137656443114142541526082900161340238606241446132751834266374035768095816610264916079745147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628904137656443114142541526082900161340238606241446132751834266374035768095816610264916079745147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH2)) = q11EdgeS002G024082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F02AtanDown ^ 2) 1 4 q11EdgeS002G024082F02AtanH2 q11EdgeS002G024082F02AtanH1 q11EdgeS002G024082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f77a231e7427d22 : q11EdgeS002G024082F02AtanH0 = N3.frac (8733723926681477516867465307951663371070170131517111718461177640361741250623350656977676682667835941265233887846499126837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanH0_exact : hsum (-q11EdgeS002G024082F02AtanDown ^ 2) 0 6 = q11EdgeS002G024082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge8 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (-422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082F02AtanH0 = N3.frac (8733723926681477516867465307951663371070170131517111718461177640361741250623350656977676682667835941265233887846499126837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f77a231e7427d22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082F02AtanH1 = N3.frac (9628904137656443114142541526082900161340238606241446132751834266374035768095816610264916079745147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f3368ffdde19da04
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-422163038789121889009 : Int) * (9628904137656443114142541526082900161340238606241446132751834266374035768095816610264916079745147 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4064967430962193247534624656184426344312849101305734623035904963790009423870768209551002015442951240043935283940389323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH1) = N3.frac (-4064967430962193247534624656184426344312849101305734623035904963790009423870768209551002015442951240043935283940389323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4064967430962193247534624656184426344312849101305734623035904963790009423870768209551002015442951240043935283940389323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733723926681477516867465307951663371070170131517111718461177640361741250623350656977676682667835941265233887846499126837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH1)) = N3.frac (8733723926681477516867465307951663371070170131517111718461177640361741250623350656977676682667835941265233887846499126837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733723926681477516867465307951663371070170131517111718461177640361741250623350656977676682667835941265233887846499126837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733723926681477516867465307951663371070170131517111718461177640361741250623350656977676682667835941265233887846499126837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082F02AtanDown ^ 2)) * q11EdgeS002G024082F02AtanH1)) = q11EdgeS002G024082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082F02AtanDown ^ 2) 0 5 q11EdgeS002G024082F02AtanH1 q11EdgeS002G024082F02AtanH0 q11EdgeS002G024082F02AtanH1_exact hBridge33
theorem q11EdgeS002G024082F02AtanP0_exact : (q11EdgeS002G024082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G024082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9700a4df5142710c : q11EdgeS002G024082F02AtanP1 = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanP1_exact : (q11EdgeS002G024082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G024082F02AtanP1 = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9700a4df5142710c
  have hBridge2 : q11EdgeS002G024082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge10 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (422163038789121889009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F02AtanP0 * (q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (422163038789121889009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (422163038789121889009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F02AtanP0 * (q11EdgeS002G024082F02AtanDown ^ 2)) = q11EdgeS002G024082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02AtanDown ^ 2) 0 q11EdgeS002G024082F02AtanP0 q11EdgeS002G024082F02AtanP1 q11EdgeS002G024082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1957877c97bb256 : q11EdgeS002G024082F02AtanP2 = N3.frac (178221631319665632655389854397132515002081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanP2_exact : (q11EdgeS002G024082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G024082F02AtanP2 = N3.frac (178221631319665632655389854397132515002081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1957877c97bb256
  have hBridge2 : q11EdgeS002G024082F02AtanP1 = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9700a4df5142710c
  have hBridge3 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge10 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (422163038789121889009 : Int) * (422163038789121889009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (178221631319665632655389854397132515002081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F02AtanP1 * (q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (178221631319665632655389854397132515002081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178221631319665632655389854397132515002081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (178221631319665632655389854397132515002081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F02AtanP1 * (q11EdgeS002G024082F02AtanDown ^ 2)) = q11EdgeS002G024082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02AtanDown ^ 2) 1 q11EdgeS002G024082F02AtanP1 q11EdgeS002G024082F02AtanP2 q11EdgeS002G024082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_84b99c592bb203f2 : q11EdgeS002G024082F02AtanP3 = N3.frac (75238585455864582995231489577949439649057766393415190286027729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanP3_exact : (q11EdgeS002G024082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G024082F02AtanP3 = N3.frac (75238585455864582995231489577949439649057766393415190286027729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84b99c592bb203f2
  have hBridge2 : q11EdgeS002G024082F02AtanP2 = N3.frac (178221631319665632655389854397132515002081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1957877c97bb256
  have hBridge3 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge10 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178221631319665632655389854397132515002081 : Int) * (422163038789121889009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (75238585455864582995231489577949439649057766393415190286027729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F02AtanP2 * (q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (75238585455864582995231489577949439649057766393415190286027729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75238585455864582995231489577949439649057766393415190286027729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (75238585455864582995231489577949439649057766393415190286027729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F02AtanP2 * (q11EdgeS002G024082F02AtanDown ^ 2)) = q11EdgeS002G024082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02AtanDown ^ 2) 2 q11EdgeS002G024082F02AtanP2 q11EdgeS002G024082F02AtanP3 q11EdgeS002G024082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b8029d8bcb2fd0a3 : q11EdgeS002G024082F02AtanP4 = N3.frac (31762949870242821955166998283989605547636238466695966569831587044226090527434330561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanP4_exact : (q11EdgeS002G024082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G024082F02AtanP4 = N3.frac (31762949870242821955166998283989605547636238466695966569831587044226090527434330561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b8029d8bcb2fd0a3
  have hBridge2 : q11EdgeS002G024082F02AtanP3 = N3.frac (75238585455864582995231489577949439649057766393415190286027729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84b99c592bb203f2
  have hBridge3 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge10 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75238585455864582995231489577949439649057766393415190286027729 : Int) * (422163038789121889009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (31762949870242821955166998283989605547636238466695966569831587044226090527434330561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F02AtanP3 * (q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (31762949870242821955166998283989605547636238466695966569831587044226090527434330561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31762949870242821955166998283989605547636238466695966569831587044226090527434330561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (31762949870242821955166998283989605547636238466695966569831587044226090527434330561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F02AtanP3 * (q11EdgeS002G024082F02AtanDown ^ 2)) = q11EdgeS002G024082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02AtanDown ^ 2) 3 q11EdgeS002G024082F02AtanP3 q11EdgeS002G024082F02AtanP4 q11EdgeS002G024082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1d64d1495b153ea : q11EdgeS002G024082F02AtanP5 = N3.frac (13409143438128254516390586891694079032329907120664325503088852809418542815260802718620024388493658704049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanP5_exact : (q11EdgeS002G024082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G024082F02AtanP5 = N3.frac (13409143438128254516390586891694079032329907120664325503088852809418542815260802718620024388493658704049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1d64d1495b153ea
  have hBridge2 : q11EdgeS002G024082F02AtanP4 = N3.frac (31762949870242821955166998283989605547636238466695966569831587044226090527434330561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b8029d8bcb2fd0a3
  have hBridge3 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge10 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31762949870242821955166998283989605547636238466695966569831587044226090527434330561 : Int) * (422163038789121889009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13409143438128254516390586891694079032329907120664325503088852809418542815260802718620024388493658704049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F02AtanP4 * (q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (13409143438128254516390586891694079032329907120664325503088852809418542815260802718620024388493658704049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13409143438128254516390586891694079032329907120664325503088852809418542815260802718620024388493658704049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13409143438128254516390586891694079032329907120664325503088852809418542815260802718620024388493658704049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F02AtanP4 * (q11EdgeS002G024082F02AtanDown ^ 2)) = q11EdgeS002G024082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02AtanDown ^ 2) 4 q11EdgeS002G024082F02AtanP4 q11EdgeS002G024082F02AtanP5 q11EdgeS002G024082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1d7ef95a2e7c8d1a : q11EdgeS002G024082F02AtanP6 = N3.frac (5660844741399437560165076075990625051340279146450199322149021125953296841762690411302038217791691545378234781418881756897441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanP6_exact : (q11EdgeS002G024082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G024082F02AtanP6 = N3.frac (5660844741399437560165076075990625051340279146450199322149021125953296841762690411302038217791691545378234781418881756897441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1d7ef95a2e7c8d1a
  have hBridge2 : q11EdgeS002G024082F02AtanP5 = N3.frac (13409143438128254516390586891694079032329907120664325503088852809418542815260802718620024388493658704049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1d64d1495b153ea
  have hBridge3 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20546606503 : Int) * (20546606503 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (422163038789121889009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082F02AtanDown ^ 2) = (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanDown) := pow_two q11EdgeS002G024082F02AtanDown
  have hBridge10 : (q11EdgeS002G024082F02AtanDown ^ 2) = N3.frac (422163038789121889009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13409143438128254516390586891694079032329907120664325503088852809418542815260802718620024388493658704049 : Int) * (422163038789121889009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5660844741399437560165076075990625051340279146450199322149021125953296841762690411302038217791691545378234781418881756897441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082F02AtanP5 * (q11EdgeS002G024082F02AtanDown ^ 2)) = N3.frac (5660844741399437560165076075990625051340279146450199322149021125953296841762690411302038217791691545378234781418881756897441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5660844741399437560165076075990625051340279146450199322149021125953296841762690411302038217791691545378234781418881756897441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5660844741399437560165076075990625051340279146450199322149021125953296841762690411302038217791691545378234781418881756897441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082F02AtanP5 * (q11EdgeS002G024082F02AtanDown ^ 2)) = q11EdgeS002G024082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082F02AtanDown ^ 2) 5 q11EdgeS002G024082F02AtanP5 q11EdgeS002G024082F02AtanP6 q11EdgeS002G024082F02AtanP5_exact hBridge19
def q11EdgeS002G024082F02AtanSeries : QI := ⟨((705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097 : Rat) / (45045 * 2 ^ 507)), ((705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G024082F02AtanShifted : QI := ⟨((705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097 : Rat) / (45045 * 2 ^ 507)), ((705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G024082F02AtanPositive : QI := ⟨((552015363562620859774317076224290372775199840805678189960313699268274615882912352577116030283920227544963020429777874452627873892700086837909226436453130097516263909476221 : Rat) / (859165191650390625 * 2 ^ 507)), ((552015363562948264294849879324101255553490160144501634021821470867770523637304049192335519799356498137659849036659282640651330864736738922338707854264559044378595251337347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G024082F02AtanValue : QI := ⟨((843017365215 : Rat) / 549755813888), ((26344292663 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_a117dc7495778f3a : q11EdgeS002G024082F02AtanSeries.lo = N3.frac (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d8cdd9052aad88d : q11EdgeS002G024082F02AtanSeries.hi = N3.frac (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanSeries_exact : atser q11EdgeS002G024082F02AtanRatio = q11EdgeS002G024082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082F02AtanRatio q11EdgeS002G024082F02AtanDown q11EdgeS002G024082F02AtanUp q11EdgeS002G024082F02AtanH0 q11EdgeS002G024082F02AtanP6 q11EdgeS002G024082F02AtanSeries
    q11EdgeS002G024082F02AtanDown_exact q11EdgeS002G024082F02AtanUp_exact q11EdgeS002G024082F02AtanH0_exact q11EdgeS002G024082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F02AtanDown = N3.frac (20546606503) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G024082F02AtanUp = N3.frac (41093213007) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082F02AtanH0 = N3.frac (8733723926681477516867465307951663371070170131517111718461177640361741250623350656977676682667835941265233887846499126837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f77a231e7427d22
  have hBridge7 : q11EdgeS002G024082F02AtanP6 = N3.frac (5660844741399437560165076075990625051340279146450199322149021125953296841762690411302038217791691545378234781418881756897441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1d7ef95a2e7c8d1a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20546606503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20546606503 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20546606503 : Int) * (8733723926681477516867465307951663371070170131517111718461177640361741250623350656977676682667835941265233887846499126837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (179448388827360341157717354885486544229697259693545852890311937658494748052461089412306854053934425339737380647842851625252926021011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanH0) = N3.frac (179448388827360341157717354885486544229697259693545852890311937658494748052461089412306854053934425339737380647842851625252926021011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20546606503 : Int) * (5660844741399437560165076075990625051340279146450199322149021125953296841762690411302038217791691545378234781418881756897441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (116311149376111037094230205856438698846902888376288954758113269401596390963250656787634203142833299805638558354561979473257026354658823 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanP6) = N3.frac (116311149376111037094230205856438698846902888376288954758113269401596390963250656787634203142833299805638558354561979473257026354658823) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (116311149376111037094230205856438698846902888376288954758113269401596390963250656787634203142833299805638558354561979473257026354658823 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (116311149376111037094230205856438698846902888376288954758113269401596390963250656787634203142833299805638558354561979473257026354658823 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanP6) / (13 : Rat)) = N3.frac (116311149376111037094230205856438698846902888376288954758113269401596390963250656787634203142833299805638558354561979473257026354658823) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((179448388827360341157717354885486544229697259693545852890311937658494748052461089412306854053934425339737380647842851625252926021011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (116311149376111037094230205856438698846902888376288954758113269401596390963250656787634203142833299805638558354561979473257026354658823 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanH0) - ((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanP6) / (13 : Rat))) = N3.frac (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((179448388827360341157717354885486544229697259693545852890311937658494748052461089412306854053934425339737380647842851625252926021011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (116311149376111037094230205856438698846902888376288954758113269401596390963250656787634203142833299805638558354561979473257026354658823 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (705054319260334112203978678893635899512100663365842397741547992973431490357712448189527923964471973689329488721529556553659591583838666034362896866257079487 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanH0) + ((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanP6) / (13 : Rat))) = N3.frac (705054319260334112203978678893635899512100663365842397741547992973431490357712448189527923964471973689329488721529556553659591583838666034362896866257079487) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41093213007 : Int) * 549755813888 - (20546606503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G024082F02AtanUp - q11EdgeS002G024082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((705054319260334112203978678893635899512100663365842397741547992973431490357712448189527923964471973689329488721529556553659591583838666034362896866257079487 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanH0) + ((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G024082F02AtanUp - q11EdgeS002G024082F02AtanDown)) = N3.frac (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082F02AtanSeries.lo = N3.frac (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a117dc7495778f3a
  have hBridge52 : q11EdgeS002G024082F02AtanSeries.hi = N3.frac (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d8cdd9052aad88d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanH0) - ((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanP6) / (13 : Rat))) = q11EdgeS002G024082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanH0) + ((q11EdgeS002G024082F02AtanDown * q11EdgeS002G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G024082F02AtanUp - q11EdgeS002G024082F02AtanDown)) = q11EdgeS002G024082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a877343e1d434c3a : q11EdgeS002G024082F02AtanShifted.lo = N3.frac (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55017260c5e9199b : q11EdgeS002G024082F02AtanShifted.hi = N3.frac (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanShifted_exact : atanS q11EdgeS002G024082F02AtanReduced = q11EdgeS002G024082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082F02AtanReduced q11EdgeS002G024082F02AtanRatio q11EdgeS002G024082F02AtanIndex q11EdgeS002G024082F02AtanSeries q11EdgeS002G024082F02AtanShifted
    q11EdgeS002G024082F02AtanIndex_exact q11EdgeS002G024082F02AtanRatio_exact q11EdgeS002G024082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F02AtanSeries.lo = N3.frac (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a117dc7495778f3a
  have hBridge5 : q11EdgeS002G024082F02AtanSeries.hi = N3.frac (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d8cdd9052aad88d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082F02AtanSeries.lo) = N3.frac (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082F02AtanSeries.hi) = N3.frac (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082F02AtanShifted.lo = N3.frac (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a877343e1d434c3a
  have hBridge17 : q11EdgeS002G024082F02AtanShifted.hi = N3.frac (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55017260c5e9199b
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082F02AtanSeries.lo) = q11EdgeS002G024082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082F02AtanSeries.hi) = q11EdgeS002G024082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7905ec743e96bf6d : q11EdgeS002G024082F02AtanPositive.lo = N3.frac (552015363562620859774317076224290372775199840805678189960313699268274615882912352577116030283920227544963020429777874452627873892700086837909226436453130097516263909476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51affad7146d7cc9 : q11EdgeS002G024082F02AtanPositive.hi = N3.frac (552015363562948264294849879324101255553490160144501634021821470867770523637304049192335519799356498137659849036659282640651330864736738922338707854264559044378595251337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082F02AtanPositive_exact : atanP q11EdgeS002G024082F02AtanMagnitude = q11EdgeS002G024082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082F02AtanMagnitude q11EdgeS002G024082F02AtanReduced q11EdgeS002G024082F02AtanShifted q11EdgeS002G024082F02AtanPositive
    q11EdgeS002G024082F02AtanReduced_exact q11EdgeS002G024082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F02AtanMagnitude = N3.frac (246078012024887561701) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (1 : Int) * 9196934265000000000 < (246078012024887561701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236881077759887561700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082F02AtanShifted.lo = N3.frac (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a877343e1d434c3a
  have hBridge24 : q11EdgeS002G024082F02AtanShifted.hi = N3.frac (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55017260c5e9199b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (705054319277499537429684717719634928713276588200125308305066501944433776154382964543914684506258983993589131768513736743157121042862769313717577141113261247 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552015363562620859774317076224290372775199840805678189960313699268274615882912352577116030283920227544963020429777874452627873892700086837909226436453130097516263909476221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082F02AtanShifted.hi) = N3.frac (552015363562620859774317076224290372775199840805678189960313699268274615882912352577116030283920227544963020429777874452627873892700086837909226436453130097516263909476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (705054319260334111397942413717186412449085336780722214732510976525749033883987491236464934589144922151024460941694788900584382186724148284691704228471436097 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552015363562948264294849879324101255553490160144501634021821470867770523637304049192335519799356498137659849036659282640651330864736738922338707854264559044378595251337347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082F02AtanShifted.lo) = N3.frac (552015363562948264294849879324101255553490160144501634021821470867770523637304049192335519799356498137659849036659282640651330864736738922338707854264559044378595251337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082F02AtanPositive.lo = N3.frac (552015363562620859774317076224290372775199840805678189960313699268274615882912352577116030283920227544963020429777874452627873892700086837909226436453130097516263909476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7905ec743e96bf6d
  have hBridge46 : q11EdgeS002G024082F02AtanPositive.hi = N3.frac (552015363562948264294849879324101255553490160144501634021821470867770523637304049192335519799356498137659849036659282640651330864736738922338707854264559044378595251337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51affad7146d7cc9
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (552015363562620859774317076224290372775199840805678189960313699268274615882912352577116030283920227544963020429777874452627873892700086837909226436453130097516263909476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552015363562620859774317076224290372775199840805678189960313699268274615882912352577116030283920227544963020429777874452627873892700086837909226436453130097516263909476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082F02AtanShifted.hi) = q11EdgeS002G024082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (552015363562948264294849879324101255553490160144501634021821470867770523637304049192335519799356498137659849036659282640651330864736738922338707854264559044378595251337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552015363562948264294849879324101255553490160144501634021821470867770523637304049192335519799356498137659849036659282640651330864736738922338707854264559044378595251337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082F02AtanShifted.lo) = q11EdgeS002G024082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082F02AtanValue_exact : atanI q11EdgeS002G024082F02AtanArgument = q11EdgeS002G024082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082F02AtanArgument q11EdgeS002G024082F02AtanMagnitude q11EdgeS002G024082F02AtanPositive q11EdgeS002G024082F02AtanValue
    q11EdgeS002G024082F02AtanMagnitude_exact q11EdgeS002G024082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F02AtanArgument = N3.frac (246078012024887561701) (9196934265000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9196934265000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9196934264999999999 rfl
  have hInt7 : (0 : Int) * 9196934265000000000 ≤ (246078012024887561701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246078012024887561701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082F02AtanPositive.lo = N3.frac (552015363562620859774317076224290372775199840805678189960313699268274615882912352577116030283920227544963020429777874452627873892700086837909226436453130097516263909476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7905ec743e96bf6d
  have hBridge10 : q11EdgeS002G024082F02AtanPositive.hi = N3.frac (552015363562948264294849879324101255553490160144501634021821470867770523637304049192335519799356498137659849036659282640651330864736738922338707854264559044378595251337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51affad7146d7cc9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686034730430 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (552015363562620859774317076224290372775199840805678189960313699268274615882912352577116030283920227544963020429777874452627873892700086837909226436453130097516263909476221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 258651288121182808739181844082571436412360889244985717546273432763566501653973769525548138299101234797736372579830517283620834118615019045905455260068945742201263275114496 rfl
  have hInt13 : (552015363562620859774317076224290372775199840805678189960313699268274615882912352577116030283920227544963020429777874452627873892700086837909226436453130097516263909476221 : Int) * 1099511627776 < ((1686034730430 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 101333770308215898621033316790473494768299855296053963709280423867025165482375266911748984036885954554953301947820711716892328286437245431846457643406254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G024082F02AtanPositive.lo) = N3.frac (1686034730430) 1099511627776 := root129_rdn_cert (1686034730430 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686034730432 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (552015363562948264294849879324101255553490160144501634021821470867770523637304049192335519799356498137659849036659282640651330864736738922338707854264559044378595251337347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 258651307004027252456129004527040835764317197442836652526888252214929992615955185725350374130004364670106209856945131677823118998005252549542143137761087210190240871350271 rfl
  have hInt17 : (552015363562948264294849879324101255553490160144501634021821470867770523637304049192335519799356498137659849036659282640651330864736738922338707854264559044378595251337347 : Int) * 1099511627776 ≤ (1686034730432 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 101333751425371454904086156346004095416343547098203028728665604415661674520393850711946748205982824682583464670706097322690043407047011928209769765714112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G024082F02AtanPositive.hi) = N3.frac (1686034730432) 1099511627776 := root129_rup_cert (1686034730432 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082F02AtanValue.lo = N3.frac (843017365215) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G024082F02AtanValue.hi = N3.frac (26344292663) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686034730430 : Int) * 549755813888 = (843017365215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082F02AtanPositive.lo) = q11EdgeS002G024082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686034730432 : Int) * 17179869184 = (26344292663 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082F02AtanPositive.hi) = q11EdgeS002G024082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082F02 : EV := ⟨⟨((867254060955 : Rat) / 274877906944), ((3469016243951 : Rat) / 1099511627776)⟩, ⟨((3491812607581 : Rat) / 2199023255552), ((1745906303817 : Rat) / 1099511627776)⟩, ⟨((843017365215 : Rat) / 549755813888), ((26344292663 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS002G024082F02AtU_exact : edge q11EdgeS002G024082F02U q11EdgeS002G024082Y = q11EdgeS002G024082F02 := by
  refine q11Edge082_exact q11EdgeS002G024082F02U q11EdgeS002G024082Y q11EdgeS002G024082F02LogArgument q11EdgeS002G024082F02AtanArgument q11EdgeS002G024082F02LogValue q11EdgeS002G024082F02AtanValue q11EdgeS002G024082F02
    q11EdgeS002G024082F02LogArgument_exact q11EdgeS002G024082F02AtanArgument_exact q11EdgeS002G024082F02LogValue_exact q11EdgeS002G024082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082F02U = N3.frac (246078012024887561701) (50322585762570245000) := rfl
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
  have hInt18 : (0 : Int) * 50322585762570245000 ≤ (246078012024887561701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246078012024887561701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082F02LogValue.lo = N3.frac (3491812607581) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G024082F02LogValue.hi = N3.frac (1745906303817) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3491812607581 : Int) * (2199023255552 : Int) = (3491812607581 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.lo) = N3.frac (3491812607581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1745906303817 : Int) * (1099511627776 : Int) = (1745906303817 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.hi) = N3.frac (1745906303817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082F02AtanValue.lo = N3.frac (843017365215) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G024082F02AtanValue.hi = N3.frac (26344292663) (17179869184) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3491812607581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1292789352029 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.lo) - (1 : Rat)) = N3.frac (1292789352029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (246078012024887561701 : Int) * (1292789352029 : Int) * (110660536371401944666986250240000 : Int) = (318127033714238861113017547041329 : Int) * 50322585762570245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.lo) - (1 : Rat))) = N3.frac (318127033714238861113017547041329) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (843017365215 : Int) * (86453544040157769271083008 : Int) = (24228672787924539349921875 : Int) * 10064517152514049 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082F02AtanValue.lo) = N3.frac (24228672787924539349921875) (86453544040157769271083008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86453544040157769271083008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110660536371401944666986250240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((318127033714238861113017547041329 : Int) * 86453544040157769271083008 + (24228672787924539349921875 : Int) * 110660536371401944666986250240000) * (110660536371401944666986250240000 : Int) = (349139734882782271480917547041329 : Int) * 110660536371401944666986250240000 * 86453544040157769271083008 := rfl
  have hBridge57 : ((q11EdgeS002G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F02AtanValue.lo)) = N3.frac (349139734882782271480917547041329) (110660536371401944666986250240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1745906303817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (646394676041 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.hi) - (1 : Rat)) = N3.frac (646394676041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (246078012024887561701 : Int) * (646394676041 : Int) * (55330268185700972333493125120000 : Int) = (159063516863640497875168293905741 : Int) * 50322585762570245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.hi) - (1 : Rat))) = N3.frac (159063516863640497875168293905741) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2701673251254930289721344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (26344292663 : Int) * (2701673251254930289721344 : Int) = (757146024623539992796875 : Int) * 10064517152514049 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082F02AtanValue.hi) = N3.frac (757146024623539992796875) (2701673251254930289721344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2701673251254930289721344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55330268185700972333493125120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((159063516863640497875168293905741 : Int) * 2701673251254930289721344 + (757146024623539992796875 : Int) * 55330268185700972333493125120000) * (55330268185700972333493125120000 : Int) = (174569867447930596927648293905741 : Int) * 55330268185700972333493125120000 * 2701673251254930289721344 := rfl
  have hBridge77 : ((q11EdgeS002G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F02AtanValue.hi)) = N3.frac (174569867447930596927648293905741) (55330268185700972333493125120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110660536371401944666986250240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3469016243820 : Int) * 110660536371401944666986250240000 ≤ (349139734882782271480917547041329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21757315666271702301328019554304 rfl
  have hInt80 : (349139734882782271480917547041329 : Int) * 1099511627776 < ((3469016243820 : Int)+1) * 110660536371401944666986250240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88903220705130242365658230685695 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F02AtanValue.lo))) = N3.frac (3469016243820) 1099511627776 := root129_rdn_cert (3469016243820 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55330268185700972333493125120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3469016243951 : Int)-1) * 55330268185700972333493125120000 < (174569867447930596927648293905741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8157408396732445000754597462015 rfl
  have hInt84 : (174569867447930596927648293905741 : Int) * 1099511627776 ≤ (3469016243951 : Int) * 55330268185700972333493125120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47172859788968527332738527657984 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F02AtanValue.hi))) = N3.frac (3469016243951) 1099511627776 := root129_rup_cert (3469016243951 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082F02.g.lo = N3.frac (867254060955) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3469016243820 : Int) * 274877906944 = (867254060955 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F02AtanValue.lo))) = q11EdgeS002G024082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082F02.g.hi = N3.frac (3469016243951) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3469016243951 : Int) * 1099511627776 = (3469016243951 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082F02AtanValue.hi))) = q11EdgeS002G024082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082F02.l.lo = N3.frac (3491812607581) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3491812607581 : Int) * 2199023255552 = (3491812607581 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.lo) = q11EdgeS002G024082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082F02.l.hi = N3.frac (1745906303817) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1745906303817 : Int) * 1099511627776 = (1745906303817 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082F02LogValue.hi) = q11EdgeS002G024082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082F02.a.lo = N3.frac (843017365215) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (843017365215 : Int) * 549755813888 = (843017365215 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G024082F02AtanValue.lo = q11EdgeS002G024082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082F02.a.hi = N3.frac (26344292663) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (26344292663 : Int) * 17179869184 = (26344292663 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS002G024082F02AtanValue.hi = q11EdgeS002G024082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082F02_exact : edge (q11EdgeS002G024082X + frequencyEdge 2) q11EdgeS002G024082Y = q11EdgeS002G024082F02 := by
  rw [q11EdgeS002G024082F02U_exact]
  exact q11EdgeS002G024082F02AtU_exact

end Li2Lean.P0.Q11Data
end
