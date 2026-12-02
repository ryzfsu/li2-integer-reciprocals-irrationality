/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G007.Coordinates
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
def q11EdgeS004G007082P03U : Rat := ((85581611279150882679 : Rat) / 54499985450011761250)
def q11EdgeS004G007082P03LogArgument : Rat := ((8504130874056019439963097038464822217041 : Rat) / 2970248414051493678407747763327001562500)
def q11EdgeS004G007082P03AtanArgument : Rat := ((85581611279150882679 : Rat) / 34349944467500000000)
theorem q11EdgeS004G007082P03U_exact : q11EdgeS004G007082X - pinnedEdge 3 = q11EdgeS004G007082P03U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54499985450011761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 32 - (20 : Int) * 217999941800047045000) * (54499985450011761250 : Int) = (85581611279150882679 : Int) * 217999941800047045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G007082X - pinnedEdge 3) = N3.frac (85581611279150882679) (54499985450011761250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082P03U = N3.frac (85581611279150882679) (54499985450011761250) := rfl
  have hInt9 : (54499985450011761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (54499985450011761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (85581611279150882679 : Int) * 54499985450011761250 = (85581611279150882679 : Int) * 54499985450011761250 := rfl
  have hBridge12 : (q11EdgeS004G007082X - pinnedEdge 3) = q11EdgeS004G007082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082P03LogArgument_exact : q11EdgeS004G007082P03U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082P03LogArgument := by
  have hBridge1 : q11EdgeS004G007082P03U = N3.frac (85581611279150882679) (54499985450011761250) := rfl
  have hInt2 : (54499985450011761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (54499985450011761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2970248414051493678407747763327001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85581611279150882679 : Int) * (85581611279150882679 : Int) * (2970248414051493678407747763327001562500 : Int) = (7324212189135685581406847038464822217041 : Int) * 54499985450011761250 * 54499985450011761250 := rfl
  have hBridge6 : (q11EdgeS004G007082P03U * q11EdgeS004G007082P03U) = N3.frac (7324212189135685581406847038464822217041) (2970248414051493678407747763327001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03U ^ 2) = (q11EdgeS004G007082P03U * q11EdgeS004G007082P03U) := pow_two q11EdgeS004G007082P03U
  have hBridge8 : (q11EdgeS004G007082P03U ^ 2) = N3.frac (7324212189135685581406847038464822217041) (2970248414051493678407747763327001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt10 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27479955574000000 : Int) * (27479955574000000 : Int) * (1900958984992955954180958568529281 : Int) = (755147958349013669476000000000000 : Int) * 43599988360009409 * 43599988360009409 := rfl
  have hBridge14 : (q11EdgeS004G007082Y * q11EdgeS004G007082Y) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G007082Y ^ 2) = (q11EdgeS004G007082Y * q11EdgeS004G007082Y) := pow_two q11EdgeS004G007082Y
  have hBridge16 : (q11EdgeS004G007082Y ^ 2) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := hBridge15.trans hBridge14
  have hInt17 : (2970248414051493678407747763327001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2970248414051493678407747763327001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7324212189135685581406847038464822217041 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 2970248414051493678407747763327001562500) * (2970248414051493678407747763327001562500 : Int) = (8504130874056019439963097038464822217041 : Int) * 2970248414051493678407747763327001562500 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082P03U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (8504130874056019439963097038464822217041) (2970248414051493678407747763327001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082P03LogArgument = N3.frac (8504130874056019439963097038464822217041) (2970248414051493678407747763327001562500) := rfl
  have hInt23 : (2970248414051493678407747763327001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2970248414051493678407747763327001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8504130874056019439963097038464822217041 : Int) * 2970248414051493678407747763327001562500 = (8504130874056019439963097038464822217041 : Int) * 2970248414051493678407747763327001562500 := rfl
  have hBridge26 : ((q11EdgeS004G007082P03U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082P03AtanArgument_exact : q11EdgeS004G007082P03U / q11EdgeS004G007082Y = q11EdgeS004G007082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G007082P03U = N3.frac (85581611279150882679) (54499985450011761250) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (54499985450011761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34349944467500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85581611279150882679 : Int) * 43599988360009409 * (34349944467500000000 : Int) = (85581611279150882679 : Int) * 54499985450011761250 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082P03U / q11EdgeS004G007082Y) = N3.frac (85581611279150882679) (34349944467500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082P03AtanArgument = N3.frac (85581611279150882679) (34349944467500000000) := rfl
  have hInt10 : (34349944467500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34349944467500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (85581611279150882679 : Int) * 34349944467500000000 = (85581611279150882679 : Int) * 34349944467500000000 := rfl
  have hBridge13 : (q11EdgeS004G007082P03U / q11EdgeS004G007082Y) = q11EdgeS004G007082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082P03LogK : Int := 2
def q11EdgeS004G007082P03LogDown : Rat := ((49187756569 : Rat) / 68719476736)
def q11EdgeS004G007082P03LogUp : Rat := ((787004105105 : Rat) / 1099511627776)
def q11EdgeS004G007082P03LogY : Rat := ((-19531720167 : Rat) / 117907233305)
theorem q11EdgeS004G007082P03LogK_exact : logRed q11EdgeS004G007082P03LogArgument = q11EdgeS004G007082P03LogK := by
  have hBridge1 : q11EdgeS004G007082P03LogArgument = N3.frac (8504130874056019439963097038464822217041) (2970248414051493678407747763327001562500) := rfl
  have hInt2 : (2970248414051493678407747763327001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (389917423504330270247513185178493140561 : Int) * 8504130874056019439963097038464822217041 + (-1116374234514805489190442451046463405352 : Int) * 2970248414051493678407747763327001562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082P03LogArgument.num = (8504130874056019439963097038464822217041 : Int) ∧ q11EdgeS004G007082P03LogArgument.den = (2970248414051493678407747763327001562500 : Nat) := N3.canonical hInt2 (389917423504330270247513185178493140561) (-1116374234514805489190442451046463405352) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8504130874056019439963097038464822217041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8504130874056019439963097038464822217041 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8504130874056019439963097038464822217041 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 2970248414051493678407747763327001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2970248414051493678407747763327001562500 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2970248414051493678407747763327001562500 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2970248414051493678407747763327001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5940496828102987356815495526654003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8504130874056019439963097038464822217041 : Int) * 1 * (5940496828102987356815495526654003125000 : Int) = (8504130874056019439963097038464822217041 : Int) * 2970248414051493678407747763327001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082P03LogArgument / pow2z (1 : Int)) = N3.frac (8504130874056019439963097038464822217041) (5940496828102987356815495526654003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (5940496828102987356815495526654003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5940496828102987356815495526654003124999 rfl
  have hInt41 : (4 : Int) * 5940496828102987356815495526654003125000 < (8504130874056019439963097038464822217041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1750405309756108892627309008778454151122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G007082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 131 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G007082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8504130874056019439963097038464822217041 : Int) - (Nat.log2 2970248414051493678407747763327001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G007082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G007082P03LogDown_exact : rdn (q11EdgeS004G007082P03LogArgument / pow2z q11EdgeS004G007082P03LogK) = q11EdgeS004G007082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P03LogArgument = N3.frac (8504130874056019439963097038464822217041) (2970248414051493678407747763327001562500) := rfl
  have hInt10 : (2970248414051493678407747763327001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8504130874056019439963097038464822217041 : Int) * 1 * (11880993656205974713630991053308006250000 : Int) = (8504130874056019439963097038464822217041 : Int) * 2970248414051493678407747763327001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P03LogArgument / pow2z q11EdgeS004G007082P03LogK) = N3.frac (8504130874056019439963097038464822217041) (11880993656205974713630991053308006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11880993656205974713630991053308006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (787004105104 : Int) * 11880993656205974713630991053308006250000 ≤ (8504130874056019439963097038464822217041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4787416445713945743403742313510176130816 rfl
  have hInt18 : (8504130874056019439963097038464822217041 : Int) * 1099511627776 < ((787004105104 : Int)+1) * 11880993656205974713630991053308006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7093577210492028970227248739797830119183 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082P03LogArgument / pow2z q11EdgeS004G007082P03LogK)) = N3.frac (787004105104) 1099511627776 := root129_rdn_cert (787004105104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P03LogDown = N3.frac (49187756569) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787004105104 : Int) * 68719476736 = (49187756569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082P03LogArgument / pow2z q11EdgeS004G007082P03LogK)) = q11EdgeS004G007082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P03LogUp_exact : rup (q11EdgeS004G007082P03LogArgument / pow2z q11EdgeS004G007082P03LogK) = q11EdgeS004G007082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P03LogArgument = N3.frac (8504130874056019439963097038464822217041) (2970248414051493678407747763327001562500) := rfl
  have hInt10 : (2970248414051493678407747763327001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11880993656205974713630991053308006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8504130874056019439963097038464822217041 : Int) * 1 * (11880993656205974713630991053308006250000 : Int) = (8504130874056019439963097038464822217041 : Int) * 2970248414051493678407747763327001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P03LogArgument / pow2z q11EdgeS004G007082P03LogK) = N3.frac (8504130874056019439963097038464822217041) (11880993656205974713630991053308006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11880993656205974713630991053308006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((787004105105 : Int)-1) * 11880993656205974713630991053308006250000 < (8504130874056019439963097038464822217041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4787416445713945743403742313510176130815 rfl
  have hInt18 : (8504130874056019439963097038464822217041 : Int) * 1099511627776 ≤ (787004105105 : Int) * 11880993656205974713630991053308006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7093577210492028970227248739797830119184 rfl
  have hBridge19 : (rup (q11EdgeS004G007082P03LogArgument / pow2z q11EdgeS004G007082P03LogK)) = N3.frac (787004105105) 1099511627776 := root129_rup_cert (787004105105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P03LogUp = N3.frac (787004105105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787004105105 : Int) * 1099511627776 = (787004105105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082P03LogArgument / pow2z q11EdgeS004G007082P03LogK)) = q11EdgeS004G007082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P03LogY_exact : logCoordinate q11EdgeS004G007082P03LogDown = q11EdgeS004G007082P03LogY := by
  have hBridge1 : q11EdgeS004G007082P03LogDown = N3.frac (49187756569) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((49187756569 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-19531720167 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082P03LogDown - (1 : Rat)) = N3.frac (-19531720167) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((49187756569 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (117907233305 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082P03LogDown + (1 : Rat)) = N3.frac (117907233305) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19531720167 : Int) * 68719476736 * (117907233305 : Int) = (-19531720167 : Int) * 68719476736 * (117907233305 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082P03LogDown - (1 : Rat)) / (q11EdgeS004G007082P03LogDown + (1 : Rat))) = N3.frac (-19531720167) (117907233305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082P03LogDown = ((q11EdgeS004G007082P03LogDown - (1 : Rat)) / (q11EdgeS004G007082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082P03LogDown = N3.frac (-19531720167) (117907233305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt23 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19531720167 : Int) * 117907233305 = (-19531720167 : Int) * 117907233305 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082P03LogDown = q11EdgeS004G007082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082P03LogH0 : Rat := ((40356709943378590807776350351032018999015959111135216464418573147558961671525103497875123703665007585118743317468 : Rat) / 39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125)
def q11EdgeS004G007082P03LogH1 : Rat := ((2924471858485644868471985885789113064227663268473513379535295501683194894531373863738681261 : Rat) / 8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375)
def q11EdgeS004G007082P03LogH2 : Rat := ((42206146229413902065565697697374208754714001742612663958210269341408 : Rat) / 206887102725004521440660752215148912682235291822779608270358046828125)
def q11EdgeS004G007082P03LogH3 : Rat := ((2172350068875719877641725762940831617667945047 : Rat) / 14881699138523509061960978482155205420841598125)
def q11EdgeS004G007082P03LogH4 : Rat := ((156356665156174664024276 : Rat) / 1376309450898330421079475)
def q11EdgeS004G007082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P03LogP1 : Rat := ((381488092681994507889 : Rat) / 13902115665639701223025)
def q11EdgeS004G007082P03LogP2 : Rat := ((145533164858146031603223624366759283236321 : Rat) / 193268819980824793012480240027989680790150625)
def q11EdgeS004G007082P03LogP3 : Rat := ((55519169483708399402645492825138444591138670010009107685836369 : Rat) / 2686845489935123655073516262534401463405653140555579328186468140625)
def q11EdgeS004G007082P03LogP4 : Rat := ((21179902073628311042936864863644829306925385176764506457326375934627930091533615041 : Rat) / 37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625)
def q11EdgeS004G007082P03LogP5 : Rat := ((8079880445259884788793865287719657599942598027504957304996403435182190314724931772943754287187963558449 : Rat) / 519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625)
def q11EdgeS004G007082P03LogP6 : Rat := ((3082378180160737980283763979163512067455928310900260659240925457078877297237280719638461921224032253245128673996491043104161 : Rat) / 7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625)
theorem q11EdgeS004G007082P03LogH6_exact : hsum (q11EdgeS004G007082P03LogY ^ 2) 6 0 = q11EdgeS004G007082P03LogH6 := by
  have hBridge1 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt2 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge6 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge8 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082P03LogH5_exact : hsum (q11EdgeS004G007082P03LogY ^ 2) 5 1 = q11EdgeS004G007082P03LogH5 := by
  have hBridge1 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt2 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge6 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge8 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (381488092681994507889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13902115665639701223025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH6)) = q11EdgeS004G007082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 5 0 q11EdgeS004G007082P03LogH6 q11EdgeS004G007082P03LogH5 q11EdgeS004G007082P03LogH6_exact hBridge32
theorem q11EdgeS004G007082P03LogH4_exact : hsum (q11EdgeS004G007082P03LogY ^ 2) 4 2 = q11EdgeS004G007082P03LogH4 := by
  have hBridge1 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt2 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge6 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge8 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P03LogH4 = N3.frac (156356665156174664024276) (1376309450898330421079475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152923272322036713453275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (381488092681994507889 : Int) * (1 : Int) * (152923272322036713453275 : Int) = (381488092681994507889 : Int) * 13902115665639701223025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH5) = N3.frac (381488092681994507889) (152923272322036713453275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152923272322036713453275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1376309450898330421079475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152923272322036713453275 + (381488092681994507889 : Int) * 9) * (1376309450898330421079475 : Int) = (156356665156174664024276 : Int) * 9 * 152923272322036713453275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH5)) = N3.frac (156356665156174664024276) (1376309450898330421079475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1376309450898330421079475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1376309450898330421079475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156356665156174664024276 : Int) * 1376309450898330421079475 = (156356665156174664024276 : Int) * 1376309450898330421079475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH5)) = q11EdgeS004G007082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 4 1 q11EdgeS004G007082P03LogH5 q11EdgeS004G007082P03LogH4 q11EdgeS004G007082P03LogH5_exact hBridge32
theorem q11EdgeS004G007082P03LogH3_exact : hsum (q11EdgeS004G007082P03LogY ^ 2) 3 3 = q11EdgeS004G007082P03LogH3 := by
  have hBridge1 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt2 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge6 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge8 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P03LogH3 = N3.frac (2172350068875719877641725762940831617667945047) (14881699138523509061960978482155205420841598125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P03LogH4 = N3.frac (156356665156174664024276) (1376309450898330421079475) := rfl
  have hInt19 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1376309450898330421079475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2125957019789072723137282640307886488691656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (381488092681994507889 : Int) * (156356665156174664024276 : Int) * (2125957019789072723137282640307886488691656875 : Int) = (6627578440949593500634731804706446996612596 : Int) * 13902115665639701223025 * 1376309450898330421079475 := rfl
  have hBridge23 : ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH4) = N3.frac (6627578440949593500634731804706446996612596) (2125957019789072723137282640307886488691656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2125957019789072723137282640307886488691656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14881699138523509061960978482155205420841598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2125957019789072723137282640307886488691656875 + (6627578440949593500634731804706446996612596 : Int) * 7) * (14881699138523509061960978482155205420841598125 : Int) = (2172350068875719877641725762940831617667945047 : Int) * 7 * 2125957019789072723137282640307886488691656875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH4)) = N3.frac (2172350068875719877641725762940831617667945047) (14881699138523509061960978482155205420841598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14881699138523509061960978482155205420841598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14881699138523509061960978482155205420841598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2172350068875719877641725762940831617667945047 : Int) * 14881699138523509061960978482155205420841598125 = (2172350068875719877641725762940831617667945047 : Int) * 14881699138523509061960978482155205420841598125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH4)) = q11EdgeS004G007082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 3 2 q11EdgeS004G007082P03LogH4 q11EdgeS004G007082P03LogH3 q11EdgeS004G007082P03LogH4_exact hBridge32
theorem q11EdgeS004G007082P03LogH2_exact : hsum (q11EdgeS004G007082P03LogY ^ 2) 2 4 = q11EdgeS004G007082P03LogH2 := by
  have hBridge1 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt2 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge6 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge8 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P03LogH2 = N3.frac (42206146229413902065565697697374208754714001742612663958210269341408) (206887102725004521440660752215148912682235291822779608270358046828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P03LogH3 = N3.frac (2172350068875719877641725762940831617667945047) (14881699138523509061960978482155205420841598125) := rfl
  have hInt19 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14881699138523509061960978482155205420841598125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (206887102725004521440660752215148912682235291822779608270358046828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (381488092681994507889 : Int) * (2172350068875719877641725762940831617667945047 : Int) * (206887102725004521440660752215148912682235291822779608270358046828125 : Int) = (828725684412997777433547254344426218266943378056742304138659975783 : Int) * 13902115665639701223025 * 14881699138523509061960978482155205420841598125 := rfl
  have hBridge23 : ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH3) = N3.frac (828725684412997777433547254344426218266943378056742304138659975783) (206887102725004521440660752215148912682235291822779608270358046828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206887102725004521440660752215148912682235291822779608270358046828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (206887102725004521440660752215148912682235291822779608270358046828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 206887102725004521440660752215148912682235291822779608270358046828125 + (828725684412997777433547254344426218266943378056742304138659975783 : Int) * 5) * (206887102725004521440660752215148912682235291822779608270358046828125 : Int) = (42206146229413902065565697697374208754714001742612663958210269341408 : Int) * 5 * 206887102725004521440660752215148912682235291822779608270358046828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH3)) = N3.frac (42206146229413902065565697697374208754714001742612663958210269341408) (206887102725004521440660752215148912682235291822779608270358046828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (206887102725004521440660752215148912682235291822779608270358046828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206887102725004521440660752215148912682235291822779608270358046828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42206146229413902065565697697374208754714001742612663958210269341408 : Int) * 206887102725004521440660752215148912682235291822779608270358046828125 = (42206146229413902065565697697374208754714001742612663958210269341408 : Int) * 206887102725004521440660752215148912682235291822779608270358046828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH3)) = q11EdgeS004G007082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 2 3 q11EdgeS004G007082P03LogH3 q11EdgeS004G007082P03LogH2 q11EdgeS004G007082P03LogH3_exact hBridge32
theorem q11EdgeS004G007082P03LogH1_exact : hsum (q11EdgeS004G007082P03LogY ^ 2) 1 5 = q11EdgeS004G007082P03LogH1 := by
  have hBridge1 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt2 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge6 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge8 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P03LogH1 = N3.frac (2924471858485644868471985885789113064227663268473513379535295501683194894531373863738681261) (8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P03LogH2 = N3.frac (42206146229413902065565697697374208754714001742612663958210269341408) (206887102725004521440660752215148912682235291822779608270358046828125) := rfl
  have hInt19 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (206887102725004521440660752215148912682235291822779608270358046828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2876168431812095477357322413935150667463567655040635645347758054933658572488726784467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (381488092681994507889 : Int) * (42206146229413902065565697697374208754714001742612663958210269341408 : Int) * (2876168431812095477357322413935150667463567655040635645347758054933658572488726784467578125 : Int) = (16101142224516463704887823951320798921365204477625911395845815583178774014215693090367712 : Int) * 13902115665639701223025 * 206887102725004521440660752215148912682235291822779608270358046828125 := rfl
  have hBridge23 : ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH2) = N3.frac (16101142224516463704887823951320798921365204477625911395845815583178774014215693090367712) (2876168431812095477357322413935150667463567655040635645347758054933658572488726784467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2876168431812095477357322413935150667463567655040635645347758054933658572488726784467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2876168431812095477357322413935150667463567655040635645347758054933658572488726784467578125 + (16101142224516463704887823951320798921365204477625911395845815583178774014215693090367712 : Int) * 3) * (8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375 : Int) = (2924471858485644868471985885789113064227663268473513379535295501683194894531373863738681261 : Int) * 3 * 2876168431812095477357322413935150667463567655040635645347758054933658572488726784467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH2)) = N3.frac (2924471858485644868471985885789113064227663268473513379535295501683194894531373863738681261) (8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2924471858485644868471985885789113064227663268473513379535295501683194894531373863738681261 : Int) * 8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375 = (2924471858485644868471985885789113064227663268473513379535295501683194894531373863738681261 : Int) * 8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH2)) = q11EdgeS004G007082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 1 4 q11EdgeS004G007082P03LogH2 q11EdgeS004G007082P03LogH1 q11EdgeS004G007082P03LogH2_exact hBridge32
theorem q11EdgeS004G007082P03LogH0_exact : hsum (q11EdgeS004G007082P03LogY ^ 2) 0 6 = q11EdgeS004G007082P03LogH0 := by
  have hBridge1 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt2 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge6 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge8 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P03LogH0 = N3.frac (40356709943378590807776350351032018999015959111135216464418573147558961671525103497875123703665007585118743317468) (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P03LogH1 = N3.frac (2924471858485644868471985885789113064227663268473513379535295501683194894531373863738681261) (8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375) := rfl
  have hInt19 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (381488092681994507889 : Int) * (2924471858485644868471985885789113064227663268473513379535295501683194894531373863738681261 : Int) * (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 : Int) = (371883730465285472075371823954996267601928212193390144112795591033445315985180307564513025442194160096506989343 : Int) * 13902115665639701223025 * 8628505295436286432071967241805452002390702965121906936043274164800975717466180353402734375 := rfl
  have hBridge23 : ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH1) = N3.frac (371883730465285472075371823954996267601928212193390144112795591033445315985180307564513025442194160096506989343) (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 + (371883730465285472075371823954996267601928212193390144112795591033445315985180307564513025442194160096506989343 : Int) * 1) * (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 : Int) = (40356709943378590807776350351032018999015959111135216464418573147558961671525103497875123703665007585118743317468 : Int) * 1 * 39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH1)) = N3.frac (40356709943378590807776350351032018999015959111135216464418573147558961671525103497875123703665007585118743317468) (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40356709943378590807776350351032018999015959111135216464418573147558961671525103497875123703665007585118743317468 : Int) * 39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 = (40356709943378590807776350351032018999015959111135216464418573147558961671525103497875123703665007585118743317468 : Int) * 39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P03LogY ^ 2) * q11EdgeS004G007082P03LogH1)) = q11EdgeS004G007082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 0 5 q11EdgeS004G007082P03LogH1 q11EdgeS004G007082P03LogH0 q11EdgeS004G007082P03LogH1_exact hBridge32
theorem q11EdgeS004G007082P03LogP0_exact : (q11EdgeS004G007082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P03LogP0 := by
  have hBridge1 : q11EdgeS004G007082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082P03LogP1_exact : (q11EdgeS004G007082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P03LogP1 := by
  have hBridge1 : q11EdgeS004G007082P03LogP1 = N3.frac (381488092681994507889) (13902115665639701223025) := rfl
  have hBridge2 : q11EdgeS004G007082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt4 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge8 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge10 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (381488092681994507889 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 1 * 13902115665639701223025 := rfl
  have hBridge15 : (q11EdgeS004G007082P03LogP0 * (q11EdgeS004G007082P03LogY ^ 2)) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (381488092681994507889 : Int) * 13902115665639701223025 = (381488092681994507889 : Int) * 13902115665639701223025 := rfl
  have hBridge19 : (q11EdgeS004G007082P03LogP0 * (q11EdgeS004G007082P03LogY ^ 2)) = q11EdgeS004G007082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 0 q11EdgeS004G007082P03LogP0 q11EdgeS004G007082P03LogP1 q11EdgeS004G007082P03LogP0_exact hBridge19
theorem q11EdgeS004G007082P03LogP2_exact : (q11EdgeS004G007082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P03LogP2 := by
  have hBridge1 : q11EdgeS004G007082P03LogP2 = N3.frac (145533164858146031603223624366759283236321) (193268819980824793012480240027989680790150625) := rfl
  have hBridge2 : q11EdgeS004G007082P03LogP1 = N3.frac (381488092681994507889) (13902115665639701223025) := rfl
  have hBridge3 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt4 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge8 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge10 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge9.trans hBridge8
  have hInt11 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (193268819980824793012480240027989680790150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381488092681994507889 : Int) * (381488092681994507889 : Int) * (193268819980824793012480240027989680790150625 : Int) = (145533164858146031603223624366759283236321 : Int) * 13902115665639701223025 * 13902115665639701223025 := rfl
  have hBridge15 : (q11EdgeS004G007082P03LogP1 * (q11EdgeS004G007082P03LogY ^ 2)) = N3.frac (145533164858146031603223624366759283236321) (193268819980824793012480240027989680790150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193268819980824793012480240027989680790150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (193268819980824793012480240027989680790150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145533164858146031603223624366759283236321 : Int) * 193268819980824793012480240027989680790150625 = (145533164858146031603223624366759283236321 : Int) * 193268819980824793012480240027989680790150625 := rfl
  have hBridge19 : (q11EdgeS004G007082P03LogP1 * (q11EdgeS004G007082P03LogY ^ 2)) = q11EdgeS004G007082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 1 q11EdgeS004G007082P03LogP1 q11EdgeS004G007082P03LogP2 q11EdgeS004G007082P03LogP1_exact hBridge19
theorem q11EdgeS004G007082P03LogP3_exact : (q11EdgeS004G007082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P03LogP3 := by
  have hBridge1 : q11EdgeS004G007082P03LogP3 = N3.frac (55519169483708399402645492825138444591138670010009107685836369) (2686845489935123655073516262534401463405653140555579328186468140625) := rfl
  have hBridge2 : q11EdgeS004G007082P03LogP2 = N3.frac (145533164858146031603223624366759283236321) (193268819980824793012480240027989680790150625) := rfl
  have hBridge3 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt4 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge8 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge10 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge9.trans hBridge8
  have hInt11 : (193268819980824793012480240027989680790150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2686845489935123655073516262534401463405653140555579328186468140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145533164858146031603223624366759283236321 : Int) * (381488092681994507889 : Int) * (2686845489935123655073516262534401463405653140555579328186468140625 : Int) = (55519169483708399402645492825138444591138670010009107685836369 : Int) * 193268819980824793012480240027989680790150625 * 13902115665639701223025 := rfl
  have hBridge15 : (q11EdgeS004G007082P03LogP2 * (q11EdgeS004G007082P03LogY ^ 2)) = N3.frac (55519169483708399402645492825138444591138670010009107685836369) (2686845489935123655073516262534401463405653140555579328186468140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2686845489935123655073516262534401463405653140555579328186468140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2686845489935123655073516262534401463405653140555579328186468140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55519169483708399402645492825138444591138670010009107685836369 : Int) * 2686845489935123655073516262534401463405653140555579328186468140625 = (55519169483708399402645492825138444591138670010009107685836369 : Int) * 2686845489935123655073516262534401463405653140555579328186468140625 := rfl
  have hBridge19 : (q11EdgeS004G007082P03LogP2 * (q11EdgeS004G007082P03LogY ^ 2)) = q11EdgeS004G007082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 2 q11EdgeS004G007082P03LogP2 q11EdgeS004G007082P03LogP3 q11EdgeS004G007082P03LogP2_exact hBridge19
theorem q11EdgeS004G007082P03LogP4_exact : (q11EdgeS004G007082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P03LogP4 := by
  have hBridge1 : q11EdgeS004G007082P03LogP4 = N3.frac (21179902073628311042936864863644829306925385176764506457326375934627930091533615041) (37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625) := rfl
  have hBridge2 : q11EdgeS004G007082P03LogP3 = N3.frac (55519169483708399402645492825138444591138670010009107685836369) (2686845489935123655073516262534401463405653140555579328186468140625) := rfl
  have hBridge3 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt4 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge8 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge10 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge9.trans hBridge8
  have hInt11 : (2686845489935123655073516262534401463405653140555579328186468140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55519169483708399402645492825138444591138670010009107685836369 : Int) * (381488092681994507889 : Int) * (37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625 : Int) = (21179902073628311042936864863644829306925385176764506457326375934627930091533615041 : Int) * 2686845489935123655073516262534401463405653140555579328186468140625 * 13902115665639701223025 := rfl
  have hBridge15 : (q11EdgeS004G007082P03LogP3 * (q11EdgeS004G007082P03LogY ^ 2)) = N3.frac (21179902073628311042936864863644829306925385176764506457326375934627930091533615041) (37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21179902073628311042936864863644829306925385176764506457326375934627930091533615041 : Int) * 37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625 = (21179902073628311042936864863644829306925385176764506457326375934627930091533615041 : Int) * 37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625 := rfl
  have hBridge19 : (q11EdgeS004G007082P03LogP3 * (q11EdgeS004G007082P03LogY ^ 2)) = q11EdgeS004G007082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 3 q11EdgeS004G007082P03LogP3 q11EdgeS004G007082P03LogP4 q11EdgeS004G007082P03LogP3_exact hBridge19
theorem q11EdgeS004G007082P03LogP5_exact : (q11EdgeS004G007082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P03LogP5 := by
  have hBridge1 : q11EdgeS004G007082P03LogP5 = N3.frac (8079880445259884788793865287719657599942598027504957304996403435182190314724931772943754287187963558449) (519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625) := rfl
  have hBridge2 : q11EdgeS004G007082P03LogP4 = N3.frac (21179902073628311042936864863644829306925385176764506457326375934627930091533615041) (37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625) := rfl
  have hBridge3 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt4 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge8 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge10 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge9.trans hBridge8
  have hInt11 : (37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21179902073628311042936864863644829306925385176764506457326375934627930091533615041 : Int) * (381488092681994507889 : Int) * (519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625 : Int) = (8079880445259884788793865287719657599942598027504957304996403435182190314724931772943754287187963558449 : Int) * 37352836776780460744900291090066891785241138377151112277243611103034526915438010187890625 * 13902115665639701223025 := rfl
  have hBridge15 : (q11EdgeS004G007082P03LogP4 * (q11EdgeS004G007082P03LogY ^ 2)) = N3.frac (8079880445259884788793865287719657599942598027504957304996403435182190314724931772943754287187963558449) (519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8079880445259884788793865287719657599942598027504957304996403435182190314724931772943754287187963558449 : Int) * 519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625 = (8079880445259884788793865287719657599942598027504957304996403435182190314724931772943754287187963558449 : Int) * 519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625 := rfl
  have hBridge19 : (q11EdgeS004G007082P03LogP4 * (q11EdgeS004G007082P03LogY ^ 2)) = q11EdgeS004G007082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 4 q11EdgeS004G007082P03LogP4 q11EdgeS004G007082P03LogP5 q11EdgeS004G007082P03LogP4_exact hBridge19
theorem q11EdgeS004G007082P03LogP6_exact : (q11EdgeS004G007082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P03LogP6 := by
  have hBridge1 : q11EdgeS004G007082P03LogP6 = N3.frac (3082378180160737980283763979163512067455928310900260659240925457078877297237280719638461921224032253245128673996491043104161) (7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625) := rfl
  have hBridge2 : q11EdgeS004G007082P03LogP5 = N3.frac (8079880445259884788793865287719657599942598027504957304996403435182190314724931772943754287187963558449) (519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625) := rfl
  have hBridge3 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hInt4 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge8 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge10 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge9.trans hBridge8
  have hInt11 : (519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8079880445259884788793865287719657599942598027504957304996403435182190314724931772943754287187963558449 : Int) * (381488092681994507889 : Int) * (7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625 : Int) = (3082378180160737980283763979163512067455928310900260659240925457078877297237280719638461921224032253245128673996491043104161 : Int) * 519283457310562406957155565286714580927454946739504237926049059175656056565453547926111826989906667857431640625 * 13902115665639701223025 := rfl
  have hBridge15 : (q11EdgeS004G007082P03LogP5 * (q11EdgeS004G007082P03LogY ^ 2)) = N3.frac (3082378180160737980283763979163512067455928310900260659240925457078877297237280719638461921224032253245128673996491043104161) (7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3082378180160737980283763979163512067455928310900260659240925457078877297237280719638461921224032253245128673996491043104161 : Int) * 7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625 = (3082378180160737980283763979163512067455928310900260659240925457078877297237280719638461921224032253245128673996491043104161 : Int) * 7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625 := rfl
  have hBridge19 : (q11EdgeS004G007082P03LogP5 * (q11EdgeS004G007082P03LogY ^ 2)) = q11EdgeS004G007082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03LogY ^ 2) 5 q11EdgeS004G007082P03LogP5 q11EdgeS004G007082P03LogP6 q11EdgeS004G007082P03LogP5_exact hBridge19
def q11EdgeS004G007082P03LogPositive : QI := ⟨((144572920275 : Rat) / 137438953472), ((578291681261 : Rat) / 549755813888)⟩
theorem q11EdgeS004G007082P03LogPositive_exact : logPos q11EdgeS004G007082P03LogArgument q11EdgeS004G007082P03LogK = q11EdgeS004G007082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082P03LogArgument q11EdgeS004G007082P03LogK q11EdgeS004G007082P03LogDown q11EdgeS004G007082P03LogUp q11EdgeS004G007082P03LogY q11EdgeS004G007082P03LogH0 q11EdgeS004G007082P03LogP6 q11EdgeS004G007082P03LogPositive
    q11EdgeS004G007082P03LogDown_exact q11EdgeS004G007082P03LogUp_exact q11EdgeS004G007082P03LogY_exact q11EdgeS004G007082P03LogH0_exact q11EdgeS004G007082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P03LogDown = N3.frac (49187756569) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G007082P03LogUp = N3.frac (787004105105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P03LogY = N3.frac (-19531720167) (117907233305) := rfl
  have hBridge7 : q11EdgeS004G007082P03LogH0 = N3.frac (40356709943378590807776350351032018999015959111135216464418573147558961671525103497875123703665007585118743317468) (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125) := rfl
  have hBridge8 : q11EdgeS004G007082P03LogP6 = N3.frac (3082378180160737980283763979163512067455928310900260659240925457078877297237280719638461921224032253245128673996491043104161) (7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (49187756569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49187756568 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (117907233305 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117907233304 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19531720167 : Int) * 1 < (0 : Int) * 117907233305 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19531720166 rfl
  have hBridge16 : q11EdgeS004G007082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G007082P03LogY) = N3.frac (19531720167) (117907233305) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19531720167) (117907233305))
  have hInt18 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19531720167 : Int) * (40356709943378590807776350351032018999015959111135216464418573147558961671525103497875123703665007585118743317468 : Int) * (4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125 : Int) = (-788235965474857050196286162576909614745807161725807101681994683075542038501306893636209795290493560462471727943486218977156 : Int) * 117907233305 * 39984826212913305335700978527077022731414030898941826320305777556525516355539923190310610678222813425022236328125 := rfl
  have hBridge22 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0) = N3.frac (-788235965474857050196286162576909614745807161725807101681994683075542038501306893636209795290493560462471727943486218977156) (4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-788235965474857050196286162576909614745807161725807101681994683075542038501306893636209795290493560462471727943486218977156 : Int) * (4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125 : Int) = (-1576471930949714100392572325153819229491614323451614203363989366151084077002613787272419590580987120924943455886972437954312 : Int) * 1 * 4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0)) = N3.frac (-1576471930949714100392572325153819229491614323451614203363989366151084077002613787272419590580987120924943455886972437954312) (4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (851188669403876672957476206377809741963568997759384415951985414275136571841397708225939374834949862517792489360700423052595798187499244384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19531720167 : Int) * (3082378180160737980283763979163512067455928310900260659240925457078877297237280719638461921224032253245128673996491043104161 : Int) * (851188669403876672957476206377809741963568997759384415951985414275136571841397708225939374834949862517792489360700423052595798187499244384765625 : Int) = (60204148063766245311111241294496136438476819373716867043652698661771200616167849216002819655632996085766330916407232593832407685314887 : Int) * 117907233305 * 7219138686784714670457394516995445175784578195852395808635460834207864223291535644145096708110310472167112897558464367468144775390625 := rfl
  have hBridge32 : ((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) = N3.frac (60204148063766245311111241294496136438476819373716867043652698661771200616167849216002819655632996085766330916407232593832407685314887) (851188669403876672957476206377809741963568997759384415951985414275136571841397708225939374834949862517792489360700423052595798187499244384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (117907233305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19531720167 : Int) * (-19531720167 : Int) * (13902115665639701223025 : Int) = (381488092681994507889 : Int) * 117907233305 * 117907233305 := rfl
  have hBridge37 : (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) = N3.frac (381488092681994507889) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G007082P03LogY ^ 2) = (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogY) := pow_two q11EdgeS004G007082P03LogY
  have hBridge39 : (q11EdgeS004G007082P03LogY ^ 2) = N3.frac (381488092681994507889) (13902115665639701223025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13902115665639701223025 - (381488092681994507889 : Int) * 1) * (13902115665639701223025 : Int) = (13520627572957706715136 : Int) * 1 * 13902115665639701223025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2)) = N3.frac (13520627572957706715136) (13902115665639701223025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (851188669403876672957476206377809741963568997759384415951985414275136571841397708225939374834949862517792489360700423052595798187499244384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13902115665639701223025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (827831192756924327182786387902760557338312822781797740428381216194469261401203203903435087423027360185146850406779220093064619176755200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13520627572957706715136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (60204148063766245311111241294496136438476819373716867043652698661771200616167849216002819655632996085766330916407232593832407685314887 : Int) * 13902115665639701223025 * (827831192756924327182786387902760557338312822781797740428381216194469261401203203903435087423027360185146850406779220093064619176755200000000000 : Int) = (60204148063766245311111241294496136438476819373716867043652698661771200616167849216002819655632996085766330916407232593832407685314887 : Int) * 851188669403876672957476206377809741963568997759384415951985414275136571841397708225939374834949862517792489360700423052595798187499244384765625 * (13520627572957706715136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2))) = N3.frac (60204148063766245311111241294496136438476819373716867043652698661771200616167849216002819655632996085766330916407232593832407685314887) (827831192756924327182786387902760557338312822781797740428381216194469261401203203903435087423027360185146850406779220093064619176755200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (827831192756924327182786387902760557338312822781797740428381216194469261401203203903435087423027360185146850406779220093064619176755200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (413915596378462163591393193951380278669156411390898870214190608097234630700601601951717543711513680092573425203389610046532309588377600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (60204148063766245311111241294496136438476819373716867043652698661771200616167849216002819655632996085766330916407232593832407685314887 : Int) * (413915596378462163591393193951380278669156411390898870214190608097234630700601601951717543711513680092573425203389610046532309588377600000000000 : Int) = (60204148063766245311111241294496136438476819373716867043652698661771200616167849216002819655632996085766330916407232593832407685314887 : Int) * 1 * 827831192756924327182786387902760557338312822781797740428381216194469261401203203903435087423027360185146850406779220093064619176755200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2)))) = N3.frac (60204148063766245311111241294496136438476819373716867043652698661771200616167849216002819655632996085766330916407232593832407685314887) (413915596378462163591393193951380278669156411390898870214190608097234630700601601951717543711513680092573425203389610046532309588377600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G007082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G007082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G007082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G007082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((787004105105 : Int) * 68719476736 - (49187756569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G007082P03LogUp - q11EdgeS004G007082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (787004105104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (49187756569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (787004105104 : Int) = (1 : Int) * 1099511627776 * (49187756569 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G007082P03LogUp - q11EdgeS004G007082P03LogDown) / q11EdgeS004G007082P03LogDown) = N3.frac (1) (787004105104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (413915596378462163591393193951380278669156411390898870214190608097234630700601601951717543711513680092573425203389610046532309588377600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (130087758861802394271580718099005230438877729294282502067317048259130883934474789184825513737904299457665933635351020300338725870632960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1576471930949714100392572325153819229491614323451614203363989366151084077002613787272419590580987120924943455886972437954312 : Int) * 413915596378462163591393193951380278669156411390898870214190608097234630700601601951717543711513680092573425203389610046532309588377600000000000 - (60204148063766245311111241294496136438476819373716867043652698661771200616167849216002819655632996085766330916407232593832407685314887 : Int) * 4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125) * (130087758861802394271580718099005230438877729294282502067317048259130883934474789184825513737904299457665933635351020300338725870632960000000000 : Int) = (-43499775238498002382854997725051674172034463461584930364149019895428886163129521351069786738615129478343226960758632303020195954673568368786447 : Int) * 4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125 * 413915596378462163591393193951380278669156411390898870214190608097234630700601601951717543711513680092573425203389610046532309588377600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2))))) = N3.frac (-43499775238498002382854997725051674172034463461584930364149019895428886163129521351069786738615129478343226960758632303020195954673568368786447) (130087758861802394271580718099005230438877729294282502067317048259130883934474789184825513737904299457665933635351020300338725870632960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G007082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (130087758861802394271580718099005230438877729294282502067317048259130883934474789184825513737904299457665933635351020300338725870632960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6351941350673945032792027250927989767523326625697387796255715247027875192113026815665308287983608371956344415788624038102476849152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-43499775238498002382854997725051674172034463461584930364149019895428886163129521351069786738615129478343226960758632303020195954673568368786447 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 130087758861802394271580718099005230438877729294282502067317048259130883934474789184825513737904299457665933635351020300338725870632960000000000) * (6351941350673945032792027250927989767523326625697387796255715247027875192113026815665308287983608371956344415788624038102476849152000000000000000000000 : Int) = (6681648013786266455312778850867802023787066844955236141127720008605354015529483225508946333364748733487486816600465662290943126578643845917841015706893 : Int) * 130087758861802394271580718099005230438877729294282502067317048259130883934474789184825513737904299457665933635351020300338725870632960000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2))))) + ((q11EdgeS004G007082P03LogK : Rat) * L2.lo)) = N3.frac (6681648013786266455312778850867802023787066844955236141127720008605354015529483225508946333364748733487486816600465662290943126578643845917841015706893) (6351941350673945032792027250927989767523326625697387796255715247027875192113026815665308287983608371956344415788624038102476849152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (413915596378462163591393193951380278669156411390898870214190608097234630700601601951717543711513680092573425203389610046532309588377600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1576471930949714100392572325153819229491614323451614203363989366151084077002613787272419590580987120924943455886972437954312 : Int) * 413915596378462163591393193951380278669156411390898870214190608097234630700601601951717543711513680092573425203389610046532309588377600000000000 + (60204148063766245311111241294496136438476819373716867043652698661771200616167849216002819655632996085766330916407232593832407685314887 : Int) * 4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125) * (4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000 : Int) = (-1522492132022938825997067523532361287542291219508982536523444621379651645150566833731749853099467499318087029739692850444747741349261923830598131 : Int) * 4714500232945848695955196620908865778897622493752012793571082973296686882118239052841733088654241545277582943553080908203125 * 413915596378462163591393193951380278669156411390898870214190608097234630700601601951717543711513680092573425203389610046532309588377600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2))))) = N3.frac (-1522492132022938825997067523532361287542291219508982536523444621379651645150566833731749853099467499318087029739692850444747741349261923830598131) (4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (787004105104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1522492132022938825997067523532361287542291219508982536523444621379651645150566833731749853099467499318087029739692850444747741349261923830598131 : Int) * 787004105104 + (1 : Int) * 4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000) * (4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000 : Int) = (-1522492132017153504763499865850049339837133137132748577796924947298919816458677773313506983403163139466735305142935215592036913766183523830598131 : Int) * 4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000 * 787004105104 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2))))) + ((q11EdgeS004G007082P03LogUp - q11EdgeS004G007082P03LogDown) / q11EdgeS004G007082P03LogDown)) = N3.frac (-1522492132017153504763499865850049339837133137132748577796924947298919816458677773313506983403163139466735305142935215592036913766183523830598131) (4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G007082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (44463589454717615229544190756495928372663286379881714573790006729195126344791187709657158015885258603694410910520368266717337944064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1522492132017153504763499865850049339837133137132748577796924947298919816458677773313506983403163139466735305142935215592036913766183523830598131 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000) * (44463589454717615229544190756495928372663286379881714573790006729195126344791187709657158015885258603694410910520368266717337944064000000000000000000000 : Int) = (46771536109494847400524717558096932758141145007359058760150018479101647780538098080047728965621401559394980220551601588924361261068728996600192039742629 : Int) * 4553071560163083799505325133465183065360720525299887572356096689069580937706617621468892980826650481018307677237285710511855405472153600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2))))) + ((q11EdgeS004G007082P03LogUp - q11EdgeS004G007082P03LogDown) / q11EdgeS004G007082P03LogDown)) + ((q11EdgeS004G007082P03LogK : Rat) * L2.hi)) = N3.frac (46771536109494847400524717558096932758141145007359058760150018479101647780538098080047728965621401559394980220551601588924361261068728996600192039742629) (44463589454717615229544190756495928372663286379881714573790006729195126344791187709657158015885258603694410910520368266717337944064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6351941350673945032792027250927989767523326625697387796255715247027875192113026815665308287983608371956344415788624038102476849152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1156583362200 : Int) * 6351941350673945032792027250927989767523326625697387796255715247027875192113026815665308287983608371956344415788624038102476849152000000000000000000000 ≤ (6681648013786266455312778850867802023787066844955236141127720008605354015529483225508946333364748733487486816600465662290943126578643845917841015706893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4734537270026906299246277952099463035386606235120575603934074387504606918486579432893989768724015013716824484805196066841125849290307939463105733459968 rfl
  have hInt115 : (6681648013786266455312778850867802023787066844955236141127720008605354015529483225508946333364748733487486816600465662290943126578643845917841015706893 : Int) * 1099511627776 < ((1156583362200 : Int)+1) * 6351941350673945032792027250927989767523326625697387796255715247027875192113026815665308287983608371956344415788624038102476849152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1617404080647038733545749298828526732136720390576812192321640859523268273626447382771318519259593358239519930983427971261350999861692060536894266540031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2))))) + ((q11EdgeS004G007082P03LogK : Rat) * L2.lo))) = N3.frac (1156583362200) 1099511627776 := root129_rdn_cert (1156583362200 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (44463589454717615229544190756495928372663286379881714573790006729195126344791187709657158015885258603694410910520368266717337944064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1156583362522 : Int)-1) * 44463589454717615229544190756495928372663286379881714573790006729195126344791187709657158015885258603694410910520368266717337944064000000000000000000000 < (46771536109494847400524717558096932758141145007359058760150018479101647780538098080047728965621401559394980220551601588924361261068728996600192039742629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44065545719155031515898824996116325631839388274962822113816301559237938331854340653250843536392323998098167862889173103312184437944319491615695887663103 rfl
  have hInt119 : (46771536109494847400524717558096932758141145007359058760150018479101647780538098080047728965621401559394980220551601588924361261068728996600192039742629 : Int) * 1099511627776 ≤ (1156583362522 : Int) * 44463589454717615229544190756495928372663286379881714573790006729195126344791187709657158015885258603694410910520368266717337944064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398043735562583713645365760379602740823898104918892459973705169957188012936847056406314479492934605596243047631195163405153506119680508384304112336896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2))))) + ((q11EdgeS004G007082P03LogUp - q11EdgeS004G007082P03LogDown) / q11EdgeS004G007082P03LogDown)) + ((q11EdgeS004G007082P03LogK : Rat) * L2.hi))) = N3.frac (1156583362522) 1099511627776 := root129_rup_cert (1156583362522 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G007082P03LogPositive.lo = N3.frac (144572920275) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G007082P03LogPositive.hi = N3.frac (578291681261) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1156583362200 : Int) * 137438953472 = (144572920275 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2))))) + ((q11EdgeS004G007082P03LogK : Rat) * L2.lo))) = q11EdgeS004G007082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1156583362522 : Int) * 549755813888 = (578291681261 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G007082P03LogY * q11EdgeS004G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P03LogY) * q11EdgeS004G007082P03LogP6) / ((1 : Rat) - (q11EdgeS004G007082P03LogY ^ 2))))) + ((q11EdgeS004G007082P03LogUp - q11EdgeS004G007082P03LogDown) / q11EdgeS004G007082P03LogDown)) + ((q11EdgeS004G007082P03LogK : Rat) * L2.hi))) = q11EdgeS004G007082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G007082P03LogValue : QI := ⟨((144572920275 : Rat) / 137438953472), ((578291681261 : Rat) / 549755813888)⟩
theorem q11EdgeS004G007082P03LogValue_exact : logI q11EdgeS004G007082P03LogArgument = q11EdgeS004G007082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082P03LogArgument q11EdgeS004G007082P03LogK q11EdgeS004G007082P03LogPositive q11EdgeS004G007082P03LogValue q11EdgeS004G007082P03LogK_exact q11EdgeS004G007082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P03LogArgument = N3.frac (8504130874056019439963097038464822217041) (2970248414051493678407747763327001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2970248414051493678407747763327001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2970248414051493678407747763327001562499 rfl
  have hInt7 : (0 : Int) * 2970248414051493678407747763327001562500 < (8504130874056019439963097038464822217041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8504130874056019439963097038464822217040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P03LogPositive.lo = N3.frac (144572920275) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G007082P03LogPositive.hi = N3.frac (578291681261) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G007082P03LogValue.lo = N3.frac (144572920275) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G007082P03LogValue.hi = N3.frac (578291681261) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (144572920275 : Int) * 137438953472 = (144572920275 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G007082P03LogPositive.lo = q11EdgeS004G007082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (578291681261 : Int) * 549755813888 = (578291681261 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G007082P03LogPositive.hi = q11EdgeS004G007082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082P03AtanMagnitude : Rat := ((85581611279150882679 : Rat) / 34349944467500000000)
def q11EdgeS004G007082P03AtanReduced : Rat := ((34349944467500000000 : Rat) / 85581611279150882679)
def q11EdgeS004G007082P03AtanRatio : Rat := ((-16881722344150882679 : Rat) / 205513167025801765358)
def q11EdgeS004G007082P03AtanDown : Rat := ((-90318543979 : Rat) / 1099511627776)
def q11EdgeS004G007082P03AtanUp : Rat := ((-45159271989 : Rat) / 549755813888)
def q11EdgeS004G007082P03AtanIndex : Nat := 2
theorem q11EdgeS004G007082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082P03AtanArgument = q11EdgeS004G007082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082P03AtanArgument = N3.frac (85581611279150882679) (34349944467500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34349944467500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34349944467499999999 rfl
  have hInt5 : (0 : Int) * 34349944467500000000 ≤ (85581611279150882679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85581611279150882679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082P03AtanMagnitude = N3.frac (85581611279150882679) (34349944467500000000) := rfl
  have hInt8 : (34349944467500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34349944467500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85581611279150882679 : Int) * 34349944467500000000 = (85581611279150882679 : Int) * 34349944467500000000 := rfl
  have hBridge11 : q11EdgeS004G007082P03AtanArgument = q11EdgeS004G007082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082P03AtanMagnitude = q11EdgeS004G007082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G007082P03AtanMagnitude = N3.frac (85581611279150882679) (34349944467500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34349944467500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34349944467499999999 rfl
  have hInt5 : (1 : Int) * 34349944467500000000 < (85581611279150882679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51231666811650882678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34349944467500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85581611279150882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85581611279150882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34349944467500000000 * (85581611279150882679 : Int) = (34349944467500000000 : Int) * 1 * (85581611279150882679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082P03AtanMagnitude) = N3.frac (34349944467500000000) (85581611279150882679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082P03AtanReduced = N3.frac (34349944467500000000) (85581611279150882679) := rfl
  have hInt14 : (85581611279150882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (85581611279150882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34349944467500000000 : Int) * 85581611279150882679 = (34349944467500000000 : Int) * 85581611279150882679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082P03AtanMagnitude) = q11EdgeS004G007082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082P03AtanIndex_exact : atIdx q11EdgeS004G007082P03AtanReduced = q11EdgeS004G007082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G007082P03AtanReduced = N3.frac (34349944467500000000) (85581611279150882679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (85581611279150882679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85581611279150882678 rfl
  have hInt12 : (1 : Int) * 85581611279150882679 ≤ (34349944467500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189217944460849117321 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (85581611279150882679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85581611279150882678 rfl
  have hInt24 : (3 : Int) * 85581611279150882679 ≤ (34349944467500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18054721902547351963 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (85581611279150882679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85581611279150882678 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (34349944467500000000 : Int) * 8 < (5 : Int) * 85581611279150882679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153108500655754413394 rfl
  have hBridge37 : q11EdgeS004G007082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G007082P03AtanIndex]
theorem q11EdgeS004G007082P03AtanRatio_exact : (q11EdgeS004G007082P03AtanReduced - (q11EdgeS004G007082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082P03AtanReduced * ((q11EdgeS004G007082P03AtanIndex : Rat) / 4)) = q11EdgeS004G007082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G007082P03AtanReduced = N3.frac (34349944467500000000) (85581611279150882679) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G007082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G007082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G007082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (85581611279150882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171163222558301765358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34349944467500000000 : Int) * 2 - (1 : Int) * 85581611279150882679) * (171163222558301765358 : Int) = (-16881722344150882679 : Int) * 85581611279150882679 * 2 := rfl
  have hBridge16 : (q11EdgeS004G007082P03AtanReduced - ((q11EdgeS004G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-16881722344150882679) (171163222558301765358) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (85581611279150882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85581611279150882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34349944467500000000 : Int) * (1 : Int) * (85581611279150882679 : Int) = (17174972233750000000 : Int) * 85581611279150882679 * 2 := rfl
  have hBridge22 : (q11EdgeS004G007082P03AtanReduced * ((q11EdgeS004G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (17174972233750000000) (85581611279150882679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (85581611279150882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85581611279150882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 85581611279150882679 + (17174972233750000000 : Int) * 1) * (85581611279150882679 : Int) = (102756583512900882679 : Int) * 1 * 85581611279150882679 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082P03AtanReduced * ((q11EdgeS004G007082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (102756583512900882679) (85581611279150882679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (171163222558301765358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (85581611279150882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205513167025801765358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102756583512900882679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-16881722344150882679 : Int) * 85581611279150882679 * (205513167025801765358 : Int) = (-16881722344150882679 : Int) * 171163222558301765358 * (102756583512900882679 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P03AtanReduced - ((q11EdgeS004G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P03AtanReduced * ((q11EdgeS004G007082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-16881722344150882679) (205513167025801765358) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082P03AtanRatio = N3.frac (-16881722344150882679) (205513167025801765358) := rfl
  have hInt35 : (205513167025801765358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (205513167025801765358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-16881722344150882679 : Int) * 205513167025801765358 = (-16881722344150882679 : Int) * 205513167025801765358 := rfl
  have hBridge38 : ((q11EdgeS004G007082P03AtanReduced - ((q11EdgeS004G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P03AtanReduced * ((q11EdgeS004G007082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082P03AtanDown_exact : rdn q11EdgeS004G007082P03AtanRatio = q11EdgeS004G007082P03AtanDown := by
  have hBridge1 : q11EdgeS004G007082P03AtanRatio = N3.frac (-16881722344150882679) (205513167025801765358) := rfl
  have hInt2 : 0 < (205513167025801765358 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-90318543979 : Int) * 205513167025801765358 ≤ (-16881722344150882679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3641885287867987578 rfl
  have hInt4 : (-16881722344150882679 : Int) * 1099511627776 < ((-90318543979 : Int)+1) * 205513167025801765358 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201871281737933777779 rfl
  have hBridge5 : (rdn q11EdgeS004G007082P03AtanRatio) = N3.frac (-90318543979) 1099511627776 := root129_rdn_cert (-90318543979 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90318543979 : Int) * 1099511627776 = (-90318543979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082P03AtanRatio) = q11EdgeS004G007082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082P03AtanUp_exact : rup q11EdgeS004G007082P03AtanRatio = q11EdgeS004G007082P03AtanUp := by
  have hBridge1 : q11EdgeS004G007082P03AtanRatio = N3.frac (-16881722344150882679) (205513167025801765358) := rfl
  have hInt2 : 0 < (205513167025801765358 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-90318543978 : Int)-1) * 205513167025801765358 < (-16881722344150882679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3641885287867987577 rfl
  have hInt4 : (-16881722344150882679 : Int) * 1099511627776 ≤ (-90318543978 : Int) * 205513167025801765358 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201871281737933777780 rfl
  have hBridge5 : (rup q11EdgeS004G007082P03AtanRatio) = N3.frac (-90318543978) 1099511627776 := root129_rup_cert (-90318543978 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P03AtanUp = N3.frac (-45159271989) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90318543978 : Int) * 549755813888 = (-45159271989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082P03AtanRatio) = q11EdgeS004G007082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082P03AtanH0 : Rat := ((8927451981414581506742530476345218758541334105011715054607316278399460313969231346694370106552226494349462362768271051327293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G007082P03AtanH1 : Rat := ((2457124743061035942223224657290723560280276727534599972633333279774514912996030877614124501164127067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G007082P03AtanH2 : Rat := ((1218554371863561475411856336785043030037303886124072960002532955175195433293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G007082P03AtanH3 : Rat := ((143933500445839674885936454300265863298990548516495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G007082P03AtanH4 : Rat := ((13224767061282541907395967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G007082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P03AtanP1 : Rat := ((8157439386486557152441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G007082P03AtanP2 : Rat := ((66543817344202177953961176745043494512258481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G007082P03AtanP3 : Rat := ((542827156530762135468172836761194780170706064472508962683112102121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G007082P03AtanP4 : Rat := ((4428079626738542600014793249104017440021881511125911641043376616505045293153979356427361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G007082P03AtanP5 : Rat := ((36121791153655679943567430084373591323824790040913958002587664173785912810778407484098217136851340559220338201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G007082P03AtanP6 : Rat := ((294661321867272537299058423437798281360161393408672925810570292939812071884476613224712209562642869023554548560305560868171532698641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G007082P03AtanH6_exact : hsum (-q11EdgeS004G007082P03AtanDown ^ 2) 6 0 = q11EdgeS004G007082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge8 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (-8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082P03AtanH5_exact : hsum (-q11EdgeS004G007082P03AtanDown ^ 2) 5 1 = q11EdgeS004G007082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge8 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (-8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8157439386486557152441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH6)) = q11EdgeS004G007082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P03AtanDown ^ 2) 5 0 q11EdgeS004G007082P03AtanH6 q11EdgeS004G007082P03AtanH5 q11EdgeS004G007082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_022dbcc876d73578 : q11EdgeS004G007082P03AtanH4 = N3.frac (13224767061282541907395967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanH4_exact : hsum (-q11EdgeS004G007082P03AtanDown ^ 2) 4 2 = q11EdgeS004G007082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge8 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (-8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P03AtanH4 = N3.frac (13224767061282541907395967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_022dbcc876d73578
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8157439386486557152441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8157439386486557152441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH5) = N3.frac (-8157439386486557152441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8157439386486557152441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13224767061282541907395967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH5)) = N3.frac (13224767061282541907395967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13224767061282541907395967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13224767061282541907395967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH5)) = q11EdgeS004G007082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P03AtanDown ^ 2) 4 1 q11EdgeS004G007082P03AtanH5 q11EdgeS004G007082P03AtanH4 q11EdgeS004G007082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e67eff47c0a1e2f5 : q11EdgeS004G007082P03AtanH3 = N3.frac (143933500445839674885936454300265863298990548516495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanH3_exact : hsum (-q11EdgeS004G007082P03AtanDown ^ 2) 3 3 = q11EdgeS004G007082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge8 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (-8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P03AtanH3 = N3.frac (143933500445839674885936454300265863298990548516495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e67eff47c0a1e2f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P03AtanH4 = N3.frac (13224767061282541907395967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_022dbcc876d73578
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8157439386486557152441 : Int) * (13224767061282541907395967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-107880235702816288032620591235165092420967605447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH4) = N3.frac (-107880235702816288032620591235165092420967605447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-107880235702816288032620591235165092420967605447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143933500445839674885936454300265863298990548516495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH4)) = N3.frac (143933500445839674885936454300265863298990548516495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143933500445839674885936454300265863298990548516495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143933500445839674885936454300265863298990548516495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH4)) = q11EdgeS004G007082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P03AtanDown ^ 2) 3 2 q11EdgeS004G007082P03AtanH4 q11EdgeS004G007082P03AtanH3 q11EdgeS004G007082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b8774571f70c9ab : q11EdgeS004G007082P03AtanH2 = N3.frac (1218554371863561475411856336785043030037303886124072960002532955175195433293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanH2_exact : hsum (-q11EdgeS004G007082P03AtanDown ^ 2) 2 4 = q11EdgeS004G007082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge8 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (-8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P03AtanH2 = N3.frac (1218554371863561475411856336785043030037303886124072960002532955175195433293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b8774571f70c9ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P03AtanH3 = N3.frac (143933500445839674885936454300265863298990548516495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e67eff47c0a1e2f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8157439386486557152441 : Int) * (143933500445839674885936454300265863298990548516495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1174128805571772997873766245959900286228490882146195595148028464118014295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH3) = N3.frac (-1174128805571772997873766245959900286228490882146195595148028464118014295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1174128805571772997873766245959900286228490882146195595148028464118014295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218554371863561475411856336785043030037303886124072960002532955175195433293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH3)) = N3.frac (1218554371863561475411856336785043030037303886124072960002532955175195433293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218554371863561475411856336785043030037303886124072960002532955175195433293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218554371863561475411856336785043030037303886124072960002532955175195433293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH3)) = q11EdgeS004G007082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P03AtanDown ^ 2) 2 3 q11EdgeS004G007082P03AtanH3 q11EdgeS004G007082P03AtanH2 q11EdgeS004G007082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_face2c021a424955 : q11EdgeS004G007082P03AtanH1 = N3.frac (2457124743061035942223224657290723560280276727534599972633333279774514912996030877614124501164127067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanH1_exact : hsum (-q11EdgeS004G007082P03AtanDown ^ 2) 1 5 = q11EdgeS004G007082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge8 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (-8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P03AtanH1 = N3.frac (2457124743061035942223224657290723560280276727534599972633333279774514912996030877614124501164127067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_face2c021a424955
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P03AtanH2 = N3.frac (1218554371863561475411856336785043030037303886124072960002532955175195433293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b8774571f70c9ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8157439386486557152441 : Int) * (1218554371863561475411856336785043030037303886124072960002532955175195433293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9940283427615202943025413335109132085846995787333976655499777260148870280608957662396709247618213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH2) = N3.frac (-9940283427615202943025413335109132085846995787333976655499777260148870280608957662396709247618213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9940283427615202943025413335109132085846995787333976655499777260148870280608957662396709247618213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457124743061035942223224657290723560280276727534599972633333279774514912996030877614124501164127067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH2)) = N3.frac (2457124743061035942223224657290723560280276727534599972633333279774514912996030877614124501164127067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457124743061035942223224657290723560280276727534599972633333279774514912996030877614124501164127067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457124743061035942223224657290723560280276727534599972633333279774514912996030877614124501164127067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH2)) = q11EdgeS004G007082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P03AtanDown ^ 2) 1 4 q11EdgeS004G007082P03AtanH2 q11EdgeS004G007082P03AtanH1 q11EdgeS004G007082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bf3d5b613e8e3a16 : q11EdgeS004G007082P03AtanH0 = N3.frac (8927451981414581506742530476345218758541334105011715054607316278399460313969231346694370106552226494349462362768271051327293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanH0_exact : hsum (-q11EdgeS004G007082P03AtanDown ^ 2) 0 6 = q11EdgeS004G007082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge8 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (-8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P03AtanH0 = N3.frac (8927451981414581506742530476345218758541334105011715054607316278399460313969231346694370106552226494349462362768271051327293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf3d5b613e8e3a16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P03AtanH1 = N3.frac (2457124743061035942223224657290723560280276727534599972633333279774514912996030877614124501164127067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_face2c021a424955
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8157439386486557152441 : Int) * (2457124743061035942223224657290723560280276727534599972633333279774514912996030877614124501164127067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-20043846156556756415229454645217386011096467141544417350918392013883696319123392697351042563451091575942128117299013220547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH1) = N3.frac (-20043846156556756415229454645217386011096467141544417350918392013883696319123392697351042563451091575942128117299013220547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-20043846156556756415229454645217386011096467141544417350918392013883696319123392697351042563451091575942128117299013220547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8927451981414581506742530476345218758541334105011715054607316278399460313969231346694370106552226494349462362768271051327293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH1)) = N3.frac (8927451981414581506742530476345218758541334105011715054607316278399460313969231346694370106552226494349462362768271051327293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8927451981414581506742530476345218758541334105011715054607316278399460313969231346694370106552226494349462362768271051327293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8927451981414581506742530476345218758541334105011715054607316278399460313969231346694370106552226494349462362768271051327293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P03AtanDown ^ 2)) * q11EdgeS004G007082P03AtanH1)) = q11EdgeS004G007082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P03AtanDown ^ 2) 0 5 q11EdgeS004G007082P03AtanH1 q11EdgeS004G007082P03AtanH0 q11EdgeS004G007082P03AtanH1_exact hBridge33
theorem q11EdgeS004G007082P03AtanP0_exact : (q11EdgeS004G007082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G007082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb8c041be88a6899 : q11EdgeS004G007082P03AtanP1 = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanP1_exact : (q11EdgeS004G007082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G007082P03AtanP1 = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb8c041be88a6899
  have hBridge2 : q11EdgeS004G007082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge10 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8157439386486557152441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P03AtanP0 * (q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8157439386486557152441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8157439386486557152441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P03AtanP0 * (q11EdgeS004G007082P03AtanDown ^ 2)) = q11EdgeS004G007082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03AtanDown ^ 2) 0 q11EdgeS004G007082P03AtanP0 q11EdgeS004G007082P03AtanP1 q11EdgeS004G007082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8c06badecf3b7f4f : q11EdgeS004G007082P03AtanP2 = N3.frac (66543817344202177953961176745043494512258481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanP2_exact : (q11EdgeS004G007082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G007082P03AtanP2 = N3.frac (66543817344202177953961176745043494512258481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c06badecf3b7f4f
  have hBridge2 : q11EdgeS004G007082P03AtanP1 = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb8c041be88a6899
  have hBridge3 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge10 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8157439386486557152441 : Int) * (8157439386486557152441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (66543817344202177953961176745043494512258481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P03AtanP1 * (q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (66543817344202177953961176745043494512258481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66543817344202177953961176745043494512258481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (66543817344202177953961176745043494512258481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P03AtanP1 * (q11EdgeS004G007082P03AtanDown ^ 2)) = q11EdgeS004G007082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03AtanDown ^ 2) 1 q11EdgeS004G007082P03AtanP1 q11EdgeS004G007082P03AtanP2 q11EdgeS004G007082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d0dca75ba80ca544 : q11EdgeS004G007082P03AtanP3 = N3.frac (542827156530762135468172836761194780170706064472508962683112102121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanP3_exact : (q11EdgeS004G007082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G007082P03AtanP3 = N3.frac (542827156530762135468172836761194780170706064472508962683112102121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0dca75ba80ca544
  have hBridge2 : q11EdgeS004G007082P03AtanP2 = N3.frac (66543817344202177953961176745043494512258481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c06badecf3b7f4f
  have hBridge3 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge10 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66543817344202177953961176745043494512258481 : Int) * (8157439386486557152441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (542827156530762135468172836761194780170706064472508962683112102121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P03AtanP2 * (q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (542827156530762135468172836761194780170706064472508962683112102121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (542827156530762135468172836761194780170706064472508962683112102121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (542827156530762135468172836761194780170706064472508962683112102121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P03AtanP2 * (q11EdgeS004G007082P03AtanDown ^ 2)) = q11EdgeS004G007082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03AtanDown ^ 2) 2 q11EdgeS004G007082P03AtanP2 q11EdgeS004G007082P03AtanP3 q11EdgeS004G007082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c11af1b3a80a5b9 : q11EdgeS004G007082P03AtanP4 = N3.frac (4428079626738542600014793249104017440021881511125911641043376616505045293153979356427361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanP4_exact : (q11EdgeS004G007082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G007082P03AtanP4 = N3.frac (4428079626738542600014793249104017440021881511125911641043376616505045293153979356427361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c11af1b3a80a5b9
  have hBridge2 : q11EdgeS004G007082P03AtanP3 = N3.frac (542827156530762135468172836761194780170706064472508962683112102121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0dca75ba80ca544
  have hBridge3 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge10 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (542827156530762135468172836761194780170706064472508962683112102121 : Int) * (8157439386486557152441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4428079626738542600014793249104017440021881511125911641043376616505045293153979356427361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P03AtanP3 * (q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (4428079626738542600014793249104017440021881511125911641043376616505045293153979356427361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4428079626738542600014793249104017440021881511125911641043376616505045293153979356427361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4428079626738542600014793249104017440021881511125911641043376616505045293153979356427361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P03AtanP3 * (q11EdgeS004G007082P03AtanDown ^ 2)) = q11EdgeS004G007082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03AtanDown ^ 2) 3 q11EdgeS004G007082P03AtanP3 q11EdgeS004G007082P03AtanP4 q11EdgeS004G007082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b27a06f0c2303361 : q11EdgeS004G007082P03AtanP5 = N3.frac (36121791153655679943567430084373591323824790040913958002587664173785912810778407484098217136851340559220338201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanP5_exact : (q11EdgeS004G007082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G007082P03AtanP5 = N3.frac (36121791153655679943567430084373591323824790040913958002587664173785912810778407484098217136851340559220338201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b27a06f0c2303361
  have hBridge2 : q11EdgeS004G007082P03AtanP4 = N3.frac (4428079626738542600014793249104017440021881511125911641043376616505045293153979356427361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c11af1b3a80a5b9
  have hBridge3 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge10 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4428079626738542600014793249104017440021881511125911641043376616505045293153979356427361 : Int) * (8157439386486557152441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (36121791153655679943567430084373591323824790040913958002587664173785912810778407484098217136851340559220338201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P03AtanP4 * (q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (36121791153655679943567430084373591323824790040913958002587664173785912810778407484098217136851340559220338201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36121791153655679943567430084373591323824790040913958002587664173785912810778407484098217136851340559220338201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (36121791153655679943567430084373591323824790040913958002587664173785912810778407484098217136851340559220338201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P03AtanP4 * (q11EdgeS004G007082P03AtanDown ^ 2)) = q11EdgeS004G007082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03AtanDown ^ 2) 4 q11EdgeS004G007082P03AtanP4 q11EdgeS004G007082P03AtanP5 q11EdgeS004G007082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_86bbc60138725be7 : q11EdgeS004G007082P03AtanP6 = N3.frac (294661321867272537299058423437798281360161393408672925810570292939812071884476613224712209562642869023554548560305560868171532698641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanP6_exact : (q11EdgeS004G007082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G007082P03AtanP6 = N3.frac (294661321867272537299058423437798281360161393408672925810570292939812071884476613224712209562642869023554548560305560868171532698641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_86bbc60138725be7
  have hBridge2 : q11EdgeS004G007082P03AtanP5 = N3.frac (36121791153655679943567430084373591323824790040913958002587664173785912810778407484098217136851340559220338201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b27a06f0c2303361
  have hBridge3 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-90318543979 : Int) * (-90318543979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8157439386486557152441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P03AtanDown ^ 2) = (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanDown) := pow_two q11EdgeS004G007082P03AtanDown
  have hBridge10 : (q11EdgeS004G007082P03AtanDown ^ 2) = N3.frac (8157439386486557152441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36121791153655679943567430084373591323824790040913958002587664173785912810778407484098217136851340559220338201 : Int) * (8157439386486557152441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (294661321867272537299058423437798281360161393408672925810570292939812071884476613224712209562642869023554548560305560868171532698641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P03AtanP5 * (q11EdgeS004G007082P03AtanDown ^ 2)) = N3.frac (294661321867272537299058423437798281360161393408672925810570292939812071884476613224712209562642869023554548560305560868171532698641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294661321867272537299058423437798281360161393408672925810570292939812071884476613224712209562642869023554548560305560868171532698641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (294661321867272537299058423437798281360161393408672925810570292939812071884476613224712209562642869023554548560305560868171532698641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P03AtanP5 * (q11EdgeS004G007082P03AtanDown ^ 2)) = q11EdgeS004G007082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P03AtanDown ^ 2) 5 q11EdgeS004G007082P03AtanP5 q11EdgeS004G007082P03AtanP6 q11EdgeS004G007082P03AtanP5_exact hBridge19
def q11EdgeS004G007082P03AtanSeries : QI := ⟨((-12672066871704578850455362934559838523595117833641761265972726357961653767552414922136039485993444880190232244938258237675172855259944965736956490008109455635571 : Rat) / (45045 * 2 ^ 520)), ((-12672066871563775256272182266360862966571263236083385171251831336786859991527314181725288705687061085098763866454816707250221421250514166703341257953563229162381 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G007082P03AtanShifted : QI := ⟨((5627975956691666663052424551417040914777499050247441878241381174446698435088654318309001363697366346850369568742752047772840717139285997917491851804963971916949783410677257213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1125595191341018948042037665133781779420220239628377970173744028882760695549457463234368349381594727490904425375561501562003514639533709949151528778299119238878899754496189031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G007082P03AtanPositive : QI := ⟨((3506679404351080437952556060439297911965666323158007341403812436451762735287482867287352840158382742806430939824009117320042328452412709132269225617423869589818084191933013401 : Rat) / (859165191650390625 * 2 ^ 520)), ((17533397021768830266994269016414698397419305828631284281552200472707923645817184764137549757432045287298665707909511223016819343663709069188917015834205675991578728084100475907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G007082P03AtanValue : QI := ⟨((1307439104639 : Rat) / 1099511627776), ((1307439104641 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_59bc65ed3f8d3ed9 : q11EdgeS004G007082P03AtanSeries.lo = N3.frac (-12672066871704578850455362934559838523595117833641761265972726357961653767552414922136039485993444880190232244938258237675172855259944965736956490008109455635571) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49a486e5472c0ae6 : q11EdgeS004G007082P03AtanSeries.hi = N3.frac (-12672066871563775256272182266360862966571263236083385171251831336786859991527314181725288705687061085098763866454816707250221421250514166703341257953563229162381) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanSeries_exact : atser q11EdgeS004G007082P03AtanRatio = q11EdgeS004G007082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082P03AtanRatio q11EdgeS004G007082P03AtanDown q11EdgeS004G007082P03AtanUp q11EdgeS004G007082P03AtanH0 q11EdgeS004G007082P03AtanP6 q11EdgeS004G007082P03AtanSeries
    q11EdgeS004G007082P03AtanDown_exact q11EdgeS004G007082P03AtanUp_exact q11EdgeS004G007082P03AtanH0_exact q11EdgeS004G007082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P03AtanDown = N3.frac (-90318543979) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G007082P03AtanUp = N3.frac (-45159271989) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G007082P03AtanH0 = N3.frac (8927451981414581506742530476345218758541334105011715054607316278399460313969231346694370106552226494349462362768271051327293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf3d5b613e8e3a16
  have hBridge7 : q11EdgeS004G007082P03AtanP6 = N3.frac (294661321867272537299058423437798281360161393408672925810570292939812071884476613224712209562642869023554548560305560868171532698641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_86bbc60138725be7
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-90318543979 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90318543978 rfl
  have hBridge11 : q11EdgeS004G007082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-90318543979 : Int) * (8927451981414581506742530476345218758541334105011715054607316278399460313969231346694370106552226494349462362768271051327293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-806314464403803570448605323857533459629691266252833190469767281865784264097095169439240862740340184690270911406691341135096679143518847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanH0) = N3.frac (-806314464403803570448605323857533459629691266252833190469767281865784264097095169439240862740340184690270911406691341135096679143518847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G007082P03AtanDown) = N3.frac (90318543979) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-90318543979) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (90318543979 : Int) * (294661321867272537299058423437798281360161393408672925810570292939812071884476613224712209562642869023554548560305560868171532698641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (26613381557979529060823926092557188445958352749119146369848597225955329814493210398933142709001824321374648281049448932950211997358043712032539 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G007082P03AtanDown) * q11EdgeS004G007082P03AtanP6) = N3.frac (26613381557979529060823926092557188445958352749119146369848597225955329814493210398933142709001824321374648281049448932950211997358043712032539) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (26613381557979529060823926092557188445958352749119146369848597225955329814493210398933142709001824321374648281049448932950211997358043712032539 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (26613381557979529060823926092557188445958352749119146369848597225955329814493210398933142709001824321374648281049448932950211997358043712032539 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G007082P03AtanDown) * q11EdgeS004G007082P03AtanP6) / (13 : Rat)) = N3.frac (26613381557979529060823926092557188445958352749119146369848597225955329814493210398933142709001824321374648281049448932950211997358043712032539) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-806314464403803570448605323857533459629691266252833190469767281865784264097095169439240862740340184690270911406691341135096679143518847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (26613381557979529060823926092557188445958352749119146369848597225955329814493210398933142709001824321374648281049448932950211997358043712032539 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12672066871704578850455362934559838523595117833641761265972726357961653767552414922136039485993444880190232244938258237675172855259944965736956490008109455635571 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanH0) - (((-q11EdgeS004G007082P03AtanDown) * q11EdgeS004G007082P03AtanP6) / (13 : Rat))) = N3.frac (-12672066871704578850455362934559838523595117833641761265972726357961653767552414922136039485993444880190232244938258237675172855259944965736956490008109455635571) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-806314464403803570448605323857533459629691266252833190469767281865784264097095169439240862740340184690270911406691341135096679143518847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (26613381557979529060823926092557188445958352749119146369848597225955329814493210398933142709001824321374648281049448932950211997358043712032539 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12672066871704394419721166136423447013787296412325830774588174962277310716773639051700425048045380273511258862295711111362585182578839620767814798765185070140301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanH0) + (((-q11EdgeS004G007082P03AtanDown) * q11EdgeS004G007082P03AtanP6) / (13 : Rat))) = N3.frac (-12672066871704394419721166136423447013787296412325830774588174962277310716773639051700425048045380273511258862295711111362585182578839620767814798765185070140301) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-45159271989 : Int) * 1099511627776 - (-90318543979 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G007082P03AtanUp - q11EdgeS004G007082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-12672066871704394419721166136423447013787296412325830774588174962277310716773639051700425048045380273511258862295711111362585182578839620767814798765185070140301 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12672066871563775256272182266360862966571263236083385171251831336786859991527314181725288705687061085098763866454816707250221421250514166703341257953563229162381 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanH0) + (((-q11EdgeS004G007082P03AtanDown) * q11EdgeS004G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P03AtanUp - q11EdgeS004G007082P03AtanDown)) = N3.frac (-12672066871563775256272182266360862966571263236083385171251831336786859991527314181725288705687061085098763866454816707250221421250514166703341257953563229162381) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G007082P03AtanSeries.lo = N3.frac (-12672066871704578850455362934559838523595117833641761265972726357961653767552414922136039485993444880190232244938258237675172855259944965736956490008109455635571) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59bc65ed3f8d3ed9
  have hBridge53 : q11EdgeS004G007082P03AtanSeries.hi = N3.frac (-12672066871563775256272182266360862966571263236083385171251831336786859991527314181725288705687061085098763866454816707250221421250514166703341257953563229162381) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49a486e5472c0ae6
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-12672066871704578850455362934559838523595117833641761265972726357961653767552414922136039485993444880190232244938258237675172855259944965736956490008109455635571 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12672066871704578850455362934559838523595117833641761265972726357961653767552414922136039485993444880190232244938258237675172855259944965736956490008109455635571 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanH0) - (((-q11EdgeS004G007082P03AtanDown) * q11EdgeS004G007082P03AtanP6) / (13 : Rat))) = q11EdgeS004G007082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-12672066871563775256272182266360862966571263236083385171251831336786859991527314181725288705687061085098763866454816707250221421250514166703341257953563229162381 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12672066871563775256272182266360862966571263236083385171251831336786859991527314181725288705687061085098763866454816707250221421250514166703341257953563229162381 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G007082P03AtanDown * q11EdgeS004G007082P03AtanH0) + (((-q11EdgeS004G007082P03AtanDown) * q11EdgeS004G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P03AtanUp - q11EdgeS004G007082P03AtanDown)) = q11EdgeS004G007082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_51b158bf4fd99017 : q11EdgeS004G007082P03AtanShifted.lo = N3.frac (5627975956691666663052424551417040914777499050247441878241381174446698435088654318309001363697366346850369568742752047772840717139285997917491851804963971916949783410677257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fe3abe73faf0f7a : q11EdgeS004G007082P03AtanShifted.hi = N3.frac (1125595191341018948042037665133781779420220239628377970173744028882760695549457463234368349381594727490904425375561501562003514639533709949151528778299119238878899754496189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanShifted_exact : atanS q11EdgeS004G007082P03AtanReduced = q11EdgeS004G007082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082P03AtanReduced q11EdgeS004G007082P03AtanRatio q11EdgeS004G007082P03AtanIndex q11EdgeS004G007082P03AtanSeries q11EdgeS004G007082P03AtanShifted
    q11EdgeS004G007082P03AtanIndex_exact q11EdgeS004G007082P03AtanRatio_exact q11EdgeS004G007082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082P03AtanSeries.lo = N3.frac (-12672066871704578850455362934559838523595117833641761265972726357961653767552414922136039485993444880190232244938258237675172855259944965736956490008109455635571) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59bc65ed3f8d3ed9
  have hBridge9 : q11EdgeS004G007082P03AtanSeries.hi = N3.frac (-12672066871563775256272182266360862966571263236083385171251831336786859991527314181725288705687061085098763866454816707250221421250514166703341257953563229162381) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49a486e5472c0ae6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12672066871704578850455362934559838523595117833641761265972726357961653767552414922136039485993444880190232244938258237675172855259944965736956490008109455635571 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5627975956691666663052424551417040914777499050247441878241381174446698435088654318309001363697366346850369568742752047772840717139285997917491851804963971916949783410677257213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G007082P03AtanSeries.lo) = N3.frac (5627975956691666663052424551417040914777499050247441878241381174446698435088654318309001363697366346850369568742752047772840717139285997917491851804963971916949783410677257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12672066871563775256272182266360862966571263236083385171251831336786859991527314181725288705687061085098763866454816707250221421250514166703341257953563229162381 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1125595191341018948042037665133781779420220239628377970173744028882760695549457463234368349381594727490904425375561501562003514639533709949151528778299119238878899754496189031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G007082P03AtanSeries.hi) = N3.frac (1125595191341018948042037665133781779420220239628377970173744028882760695549457463234368349381594727490904425375561501562003514639533709949151528778299119238878899754496189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082P03AtanShifted.lo = N3.frac (5627975956691666663052424551417040914777499050247441878241381174446698435088654318309001363697366346850369568742752047772840717139285997917491851804963971916949783410677257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51b158bf4fd99017
  have hBridge21 : q11EdgeS004G007082P03AtanShifted.hi = N3.frac (1125595191341018948042037665133781779420220239628377970173744028882760695549457463234368349381594727490904425375561501562003514639533709949151528778299119238878899754496189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fe3abe73faf0f7a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5627975956691666663052424551417040914777499050247441878241381174446698435088654318309001363697366346850369568742752047772840717139285997917491851804963971916949783410677257213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5627975956691666663052424551417040914777499050247441878241381174446698435088654318309001363697366346850369568742752047772840717139285997917491851804963971916949783410677257213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G007082P03AtanSeries.lo) = q11EdgeS004G007082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1125595191341018948042037665133781779420220239628377970173744028882760695549457463234368349381594727490904425375561501562003514639533709949151528778299119238878899754496189031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1125595191341018948042037665133781779420220239628377970173744028882760695549457463234368349381594727490904425375561501562003514639533709949151528778299119238878899754496189031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G007082P03AtanSeries.hi) = q11EdgeS004G007082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d230b2870372ef6a : q11EdgeS004G007082P03AtanPositive.lo = N3.frac (3506679404351080437952556060439297911965666323158007341403812436451762735287482867287352840158382742806430939824009117320042328452412709132269225617423869589818084191933013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3e4ee083407b0de : q11EdgeS004G007082P03AtanPositive.hi = N3.frac (17533397021768830266994269016414698397419305828631284281552200472707923645817184764137549757432045287298665707909511223016819343663709069188917015834205675991578728084100475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P03AtanPositive_exact : atanP q11EdgeS004G007082P03AtanMagnitude = q11EdgeS004G007082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082P03AtanMagnitude q11EdgeS004G007082P03AtanReduced q11EdgeS004G007082P03AtanShifted q11EdgeS004G007082P03AtanPositive
    q11EdgeS004G007082P03AtanReduced_exact q11EdgeS004G007082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P03AtanMagnitude = N3.frac (85581611279150882679) (34349944467500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34349944467500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34349944467499999999 rfl
  have hInt7 : (1 : Int) * 34349944467500000000 < (85581611279150882679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51231666811650882678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082P03AtanShifted.lo = N3.frac (5627975956691666663052424551417040914777499050247441878241381174446698435088654318309001363697366346850369568742752047772840717139285997917491851804963971916949783410677257213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51b158bf4fd99017
  have hBridge24 : q11EdgeS004G007082P03AtanShifted.hi = N3.frac (1125595191341018948042037665133781779420220239628377970173744028882760695549457463234368349381594727490904425375561501562003514639533709949151528778299119238878899754496189031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fe3abe73faf0f7a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1125595191341018948042037665133781779420220239628377970173744028882760695549457463234368349381594727490904425375561501562003514639533709949151528778299119238878899754496189031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3506679404351080437952556060439297911965666323158007341403812436451762735287482867287352840158382742806430939824009117320042328452412709132269225617423869589818084191933013401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P03AtanShifted.hi) = N3.frac (3506679404351080437952556060439297911965666323158007341403812436451762735287482867287352840158382742806430939824009117320042328452412709132269225617423869589818084191933013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5627975956691666663052424551417040914777499050247441878241381174446698435088654318309001363697366346850369568742752047772840717139285997917491851804963971916949783410677257213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17533397021768830266994269016414698397419305828631284281552200472707923645817184764137549757432045287298665707909511223016819343663709069188917015834205675991578728084100475907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P03AtanShifted.lo) = N3.frac (17533397021768830266994269016414698397419305828631284281552200472707923645817184764137549757432045287298665707909511223016819343663709069188917015834205675991578728084100475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082P03AtanPositive.lo = N3.frac (3506679404351080437952556060439297911965666323158007341403812436451762735287482867287352840158382742806430939824009117320042328452412709132269225617423869589818084191933013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d230b2870372ef6a
  have hBridge46 : q11EdgeS004G007082P03AtanPositive.hi = N3.frac (17533397021768830266994269016414698397419305828631284281552200472707923645817184764137549757432045287298665707909511223016819343663709069188917015834205675991578728084100475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3e4ee083407b0de
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3506679404351080437952556060439297911965666323158007341403812436451762735287482867287352840158382742806430939824009117320042328452412709132269225617423869589818084191933013401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3506679404351080437952556060439297911965666323158007341403812436451762735287482867287352840158382742806430939824009117320042328452412709132269225617423869589818084191933013401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P03AtanShifted.hi) = q11EdgeS004G007082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17533397021768830266994269016414698397419305828631284281552200472707923645817184764137549757432045287298665707909511223016819343663709069188917015834205675991578728084100475907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17533397021768830266994269016414698397419305828631284281552200472707923645817184764137549757432045287298665707909511223016819343663709069188917015834205675991578728084100475907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P03AtanShifted.lo) = q11EdgeS004G007082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082P03AtanValue_exact : atanI q11EdgeS004G007082P03AtanArgument = q11EdgeS004G007082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082P03AtanArgument q11EdgeS004G007082P03AtanMagnitude q11EdgeS004G007082P03AtanPositive q11EdgeS004G007082P03AtanValue
    q11EdgeS004G007082P03AtanMagnitude_exact q11EdgeS004G007082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P03AtanArgument = N3.frac (85581611279150882679) (34349944467500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34349944467500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34349944467499999999 rfl
  have hInt7 : (0 : Int) * 34349944467500000000 ≤ (85581611279150882679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85581611279150882679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P03AtanPositive.lo = N3.frac (3506679404351080437952556060439297911965666323158007341403812436451762735287482867287352840158382742806430939824009117320042328452412709132269225617423869589818084191933013401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d230b2870372ef6a
  have hBridge10 : q11EdgeS004G007082P03AtanPositive.hi = N3.frac (17533397021768830266994269016414698397419305828631284281552200472707923645817184764137549757432045287298665707909511223016819343663709069188917015834205675991578728084100475907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3e4ee083407b0de
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1307439104639 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3506679404351080437952556060439297911965666323158007341403812436451762735287482867287352840158382742806430939824009117320042328452412709132269225617423869589818084191933013401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 361965003189100892537137452771663095640084640634880815561386129726439057521747953507966307801190246240874380350670948898090346632323109690594670774045847994081172486331826176 rfl
  have hInt13 : (3506679404351080437952556060439297911965666323158007341403812436451762735287482867287352840158382742806430939824009117320042328452412709132269225617423869589818084191933013401 : Int) * 1099511627776 < ((1307439104639 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2587032595464533318157745145100320980591888178645316253284111063791367879659223352986371718375216808936359433379847919074113479789865040911148999731222990405918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G007082P03AtanPositive.lo) = N3.frac (1307439104639) 1099511627776 := root129_rdn_cert (1307439104639 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1307439104641 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17533397021768830266994269016414698397419305828631284281552200472707923645817184764137549757432045287298665707909511223016819343663709069188917015834205675991578728084100475907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1829164077373333143047348553259270343760961656316183718994221204224060688182331690369452977197240697647408010740877852770458939793847197472516948534919303805000089241839992831 rfl
  have hInt17 : (17533397021768830266994269016414698397419305828631284281552200472707923645817184764137549757432045287298665707909511223016819343663709069188917015834205675991578728084100475907 : Int) * 1099511627776 ≤ (1307439104641 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12915823915894837910427064436100650037398902440084801625233264763364973997722524842102237153684794578238761057911716487090560192317093555536201403991424888194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G007082P03AtanPositive.hi) = N3.frac (1307439104641) 1099511627776 := root129_rup_cert (1307439104641 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082P03AtanValue.lo = N3.frac (1307439104639) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G007082P03AtanValue.hi = N3.frac (1307439104641) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1307439104639 : Int) * 1099511627776 = (1307439104639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082P03AtanPositive.lo) = q11EdgeS004G007082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1307439104641 : Int) * 1099511627776 = (1307439104641 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082P03AtanPositive.hi) = q11EdgeS004G007082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082P03 : EV := ⟨⟨((5570969773 : Rat) / 1099511627776), ((5570970029 : Rat) / 1099511627776)⟩, ⟨((144572920275 : Rat) / 274877906944), ((578291681261 : Rat) / 1099511627776)⟩, ⟨((1307439104639 : Rat) / 1099511627776), ((1307439104641 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G007082P03AtU_exact : edge q11EdgeS004G007082P03U q11EdgeS004G007082Y = q11EdgeS004G007082P03 := by
  refine q11Edge082_exact q11EdgeS004G007082P03U q11EdgeS004G007082Y q11EdgeS004G007082P03LogArgument q11EdgeS004G007082P03AtanArgument q11EdgeS004G007082P03LogValue q11EdgeS004G007082P03AtanValue q11EdgeS004G007082P03
    q11EdgeS004G007082P03LogArgument_exact q11EdgeS004G007082P03AtanArgument_exact q11EdgeS004G007082P03LogValue_exact q11EdgeS004G007082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P03U = N3.frac (85581611279150882679) (54499985450011761250) := rfl
  have hBridge5 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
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
  have hInt17 : 0 < (54499985450011761250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54499985450011761249 rfl
  have hInt18 : (0 : Int) * 54499985450011761250 ≤ (85581611279150882679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85581611279150882679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082P03LogValue.lo = N3.frac (144572920275) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G007082P03LogValue.hi = N3.frac (578291681261) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (144572920275 : Int) * (274877906944 : Int) = (144572920275 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.lo) = N3.frac (144572920275) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (578291681261 : Int) * (1099511627776 : Int) = (578291681261 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.hi) = N3.frac (578291681261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082P03AtanValue.lo = N3.frac (1307439104639) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G007082P03AtanValue.hi = N3.frac (1307439104641) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((144572920275 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-130304986669 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.lo) - (1 : Rat)) = N3.frac (-130304986669) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (54499985450011761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (85581611279150882679 : Int) * (-130304986669 : Int) * (14980841928977686872583045120000 : Int) = (-11151710716841295805126678006251 : Int) * 54499985450011761250 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.lo) - (1 : Rat))) = N3.frac (-11151710716841295805126678006251) (14980841928977686872583045120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (1307439104639 : Int) * (374521048224442171814576128 : Int) = (280690378993672322717078125 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082P03AtanValue.lo) = N3.frac (280690378993672322717078125) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14980841928977686872583045120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-11151710716841295805126678006251 : Int) * 374521048224442171814576128 + (280690378993672322717078125 : Int) * 14980841928977686872583045120000) * (14980841928977686872583045120000 : Int) = (75904442905597103556446993749 : Int) * 14980841928977686872583045120000 * 374521048224442171814576128 := rfl
  have hBridge57 : ((q11EdgeS004G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P03AtanValue.lo)) = N3.frac (75904442905597103556446993749) (14980841928977686872583045120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((578291681261 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-521219946515 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.hi) - (1 : Rat)) = N3.frac (-521219946515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (54499985450011761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11984673543182149498066436096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (85581611279150882679 : Int) * (-521219946515 : Int) * (11984673543182149498066436096000 : Int) = (-8921368570717308760912683982737 : Int) * 54499985450011761250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.hi) - (1 : Rat))) = N3.frac (-8921368570717308760912683982737) (11984673543182149498066436096000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (1307439104641 : Int) * (374521048224442171814576128 : Int) = (280690378994101697022921875 : Int) * 43599988360009409 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082P03AtanValue.hi) = N3.frac (280690378994101697022921875) (374521048224442171814576128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11984673543182149498066436096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (374521048224442171814576128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11984673543182149498066436096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8921368570717308760912683982737 : Int) * 374521048224442171814576128 + (280690378994101697022921875 : Int) * 11984673543182149498066436096000) * (11984673543182149498066436096000 : Int) = (60723557093945543820816017263 : Int) * 11984673543182149498066436096000 * 374521048224442171814576128 := rfl
  have hBridge77 : ((q11EdgeS004G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P03AtanValue.hi)) = N3.frac (60723557093945543820816017263) (11984673543182149498066436096000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14980841928977686872583045120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5570969773 : Int) * 14980841928977686872583045120000 ≤ (75904442905597103556446993749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14137820073960826000209529012224 rfl
  have hInt80 : (75904442905597103556446993749 : Int) * 1099511627776 < ((5570969773 : Int)+1) * 14980841928977686872583045120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843021855016860872373516107775 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P03AtanValue.lo))) = N3.frac (5570969773) 1099511627776 := root129_rdn_cert (5570969773 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11984673543182149498066436096000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5570970029 : Int)-1) * 11984673543182149498066436096000 < (60723557093945543820816017263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280618442383598169861115609087 rfl
  have hInt84 : (60723557093945543820816017263 : Int) * 1099511627776 ≤ (5570970029 : Int) * 11984673543182149498066436096000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11704055100798551328205320486912 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P03AtanValue.hi))) = N3.frac (5570970029) 1099511627776 := root129_rup_cert (5570970029 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082P03.g.lo = N3.frac (5570969773) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5570969773 : Int) * 1099511627776 = (5570969773 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P03AtanValue.lo))) = q11EdgeS004G007082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082P03.g.hi = N3.frac (5570970029) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5570970029 : Int) * 1099511627776 = (5570970029 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P03AtanValue.hi))) = q11EdgeS004G007082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082P03.l.lo = N3.frac (144572920275) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (144572920275 : Int) * 274877906944 = (144572920275 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.lo) = q11EdgeS004G007082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082P03.l.hi = N3.frac (578291681261) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (578291681261 : Int) * 1099511627776 = (578291681261 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P03LogValue.hi) = q11EdgeS004G007082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082P03.a.lo = N3.frac (1307439104639) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1307439104639 : Int) * 1099511627776 = (1307439104639 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G007082P03AtanValue.lo = q11EdgeS004G007082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082P03.a.hi = N3.frac (1307439104641) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1307439104641 : Int) * 1099511627776 = (1307439104641 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G007082P03AtanValue.hi = q11EdgeS004G007082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082P03_exact : edge (q11EdgeS004G007082X - pinnedEdge 3) q11EdgeS004G007082Y = q11EdgeS004G007082P03 := by
  rw [q11EdgeS004G007082P03U_exact]
  exact q11EdgeS004G007082P03AtU_exact

end Li2Lean.P0.Q11Data
end
