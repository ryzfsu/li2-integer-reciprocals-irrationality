/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G008.Coordinates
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
def q11EdgeS004G008082F03U : Rat := ((486054589792308601629 : Rat) / 85473823748375605000)
def q11EdgeS004G008082F03LogArgument : Rat := ((239259842900267549937501133677301421453641 : Rat) / 7305774546168377558641876159116025000000)
def q11EdgeS004G008082F03AtanArgument : Rat := ((486054589792308601629 : Rat) / 54870562618750000000)
theorem q11EdgeS004G008082F03U_exact : q11EdgeS004G008082X + frequencyEdge 3 = q11EdgeS004G008082F03U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 2 + (7 : Int) * 85473823748375605000) * (85473823748375605000 : Int) = (486054589792308601629 : Int) * 85473823748375605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G008082X + frequencyEdge 3) = N3.frac (486054589792308601629) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082F03U = N3.frac (486054589792308601629) (85473823748375605000) := rfl
  have hInt9 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (486054589792308601629 : Int) * 85473823748375605000 = (486054589792308601629 : Int) * 85473823748375605000 := rfl
  have hBridge12 : (q11EdgeS004G008082X + frequencyEdge 3) = q11EdgeS004G008082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082F03LogArgument_exact : q11EdgeS004G008082F03U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082F03LogArgument := by
  have hBridge1 : q11EdgeS004G008082F03U = N3.frac (486054589792308601629) (85473823748375605000) := rfl
  have hInt2 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486054589792308601629 : Int) * (486054589792308601629 : Int) * (7305774546168377558641876159116025000000 : Int) = (236249064258169385079649571177301421453641 : Int) * 85473823748375605000 * 85473823748375605000 := rfl
  have hBridge6 : (q11EdgeS004G008082F03U * q11EdgeS004G008082F03U) = N3.frac (236249064258169385079649571177301421453641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03U ^ 2) = (q11EdgeS004G008082F03U * q11EdgeS004G008082F03U) := pow_two q11EdgeS004G008082F03U
  have hBridge8 : (q11EdgeS004G008082F03U ^ 2) = N3.frac (236249064258169385079649571177301421453641) (7305774546168377558641876159116025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt10 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10974112523750000 : Int) * (10974112523750000 : Int) * (292230981846735102345675046364641 : Int) = (120431145683926594314062500000000 : Int) * 17094764749675121 * 17094764749675121 := rfl
  have hBridge14 : (q11EdgeS004G008082Y * q11EdgeS004G008082Y) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G008082Y ^ 2) = (q11EdgeS004G008082Y * q11EdgeS004G008082Y) := pow_two q11EdgeS004G008082Y
  have hBridge16 : (q11EdgeS004G008082Y ^ 2) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := hBridge15.trans hBridge14
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((236249064258169385079649571177301421453641 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 7305774546168377558641876159116025000000) * (7305774546168377558641876159116025000000 : Int) = (239259842900267549937501133677301421453641 : Int) * 7305774546168377558641876159116025000000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082F03U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (239259842900267549937501133677301421453641) (7305774546168377558641876159116025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082F03LogArgument = N3.frac (239259842900267549937501133677301421453641) (7305774546168377558641876159116025000000) := rfl
  have hInt23 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (239259842900267549937501133677301421453641 : Int) * 7305774546168377558641876159116025000000 = (239259842900267549937501133677301421453641 : Int) * 7305774546168377558641876159116025000000 := rfl
  have hBridge26 : ((q11EdgeS004G008082F03U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082F03AtanArgument_exact : q11EdgeS004G008082F03U / q11EdgeS004G008082Y = q11EdgeS004G008082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G008082F03U = N3.frac (486054589792308601629) (85473823748375605000) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (486054589792308601629 : Int) * 17094764749675121 * (54870562618750000000 : Int) = (486054589792308601629 : Int) * 85473823748375605000 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082F03U / q11EdgeS004G008082Y) = N3.frac (486054589792308601629) (54870562618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082F03AtanArgument = N3.frac (486054589792308601629) (54870562618750000000) := rfl
  have hInt10 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (486054589792308601629 : Int) * 54870562618750000000 = (486054589792308601629 : Int) * 54870562618750000000 := rfl
  have hBridge13 : (q11EdgeS004G008082F03U / q11EdgeS004G008082Y) = q11EdgeS004G008082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082F03LogK : Int := 5
def q11EdgeS004G008082F03LogDown : Rat := ((1125261332945 : Rat) / 1099511627776)
def q11EdgeS004G008082F03LogUp : Rat := ((562630666473 : Rat) / 549755813888)
def q11EdgeS004G008082F03LogY : Rat := ((25749705169 : Rat) / 2224772960721)
theorem q11EdgeS004G008082F03LogK_exact : logRed q11EdgeS004G008082F03LogArgument = q11EdgeS004G008082F03LogK := by
  have hBridge1 : q11EdgeS004G008082F03LogArgument = N3.frac (239259842900267549937501133677301421453641) (7305774546168377558641876159116025000000) := rfl
  have hInt2 : (7305774546168377558641876159116025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3273381375351786572639479467209901988039 : Int) * 239259842900267549937501133677301421453641 + (107201325290018042551150083963814245219167 : Int) * 7305774546168377558641876159116025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082F03LogArgument.num = (239259842900267549937501133677301421453641 : Int) ∧ q11EdgeS004G008082F03LogArgument.den = (7305774546168377558641876159116025000000 : Nat) := N3.canonical hInt2 (-3273381375351786572639479467209901988039) (107201325290018042551150083963814245219167) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 239259842900267549937501133677301421453641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (239259842900267549937501133677301421453641 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 239259842900267549937501133677301421453641 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7305774546168377558641876159116025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7305774546168377558641876159116025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7305774546168377558641876159116025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (233784785477388081876540037091712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (239259842900267549937501133677301421453641 : Int) * 1 * (233784785477388081876540037091712800000000 : Int) = (239259842900267549937501133677301421453641 : Int) * 7305774546168377558641876159116025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082F03LogArgument / pow2z (5 : Int)) = N3.frac (239259842900267549937501133677301421453641) (233784785477388081876540037091712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (233784785477388081876540037091712800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233784785477388081876540037091712799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (239259842900267549937501133677301421453641 : Int) * 3 ≤ (4 : Int) * 233784785477388081876540037091712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217359613208749677693656747334946935639077 rfl
  have hBridge42 : (q11EdgeS004G008082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (233784785477388081876540037091712800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233784785477388081876540037091712799999999 rfl
  have hInt45 : (2 : Int) * 233784785477388081876540037091712800000000 ≤ (239259842900267549937501133677301421453641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250209957746026486059423326848478664360923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G008082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 239259842900267549937501133677301421453641 : Int) - (Nat.log2 7305774546168377558641876159116025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G008082F03LogDown_exact : rdn (q11EdgeS004G008082F03LogArgument / pow2z q11EdgeS004G008082F03LogK) = q11EdgeS004G008082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G008082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G008082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F03LogArgument = N3.frac (239259842900267549937501133677301421453641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (233784785477388081876540037091712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239259842900267549937501133677301421453641 : Int) * 1 * (233784785477388081876540037091712800000000 : Int) = (239259842900267549937501133677301421453641 : Int) * 7305774546168377558641876159116025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F03LogArgument / pow2z q11EdgeS004G008082F03LogK) = N3.frac (239259842900267549937501133677301421453641) (233784785477388081876540037091712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (233784785477388081876540037091712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1125261332945 : Int) * 233784785477388081876540037091712800000000 ≤ (239259842900267549937501133677301421453641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156619488240999492894572064373228031932416 rfl
  have hInt18 : (239259842900267549937501133677301421453641 : Int) * 1099511627776 < ((1125261332945 : Int)+1) * 233784785477388081876540037091712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77165297236388588981967972718484768067583 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082F03LogArgument / pow2z q11EdgeS004G008082F03LogK)) = N3.frac (1125261332945) 1099511627776 := root129_rdn_cert (1125261332945 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082F03LogDown = N3.frac (1125261332945) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125261332945 : Int) * 1099511627776 = (1125261332945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082F03LogArgument / pow2z q11EdgeS004G008082F03LogK)) = q11EdgeS004G008082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082F03LogUp_exact : rup (q11EdgeS004G008082F03LogArgument / pow2z q11EdgeS004G008082F03LogK) = q11EdgeS004G008082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G008082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G008082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F03LogArgument = N3.frac (239259842900267549937501133677301421453641) (7305774546168377558641876159116025000000) := rfl
  have hInt10 : (7305774546168377558641876159116025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (233784785477388081876540037091712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239259842900267549937501133677301421453641 : Int) * 1 * (233784785477388081876540037091712800000000 : Int) = (239259842900267549937501133677301421453641 : Int) * 7305774546168377558641876159116025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F03LogArgument / pow2z q11EdgeS004G008082F03LogK) = N3.frac (239259842900267549937501133677301421453641) (233784785477388081876540037091712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (233784785477388081876540037091712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1125261332946 : Int)-1) * 233784785477388081876540037091712800000000 < (239259842900267549937501133677301421453641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156619488240999492894572064373228031932415 rfl
  have hInt18 : (239259842900267549937501133677301421453641 : Int) * 1099511627776 ≤ (1125261332946 : Int) * 233784785477388081876540037091712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77165297236388588981967972718484768067584 rfl
  have hBridge19 : (rup (q11EdgeS004G008082F03LogArgument / pow2z q11EdgeS004G008082F03LogK)) = N3.frac (1125261332946) 1099511627776 := root129_rup_cert (1125261332946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082F03LogUp = N3.frac (562630666473) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125261332946 : Int) * 549755813888 = (562630666473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082F03LogArgument / pow2z q11EdgeS004G008082F03LogK)) = q11EdgeS004G008082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082F03LogY_exact : logCoordinate q11EdgeS004G008082F03LogDown = q11EdgeS004G008082F03LogY := by
  have hBridge1 : q11EdgeS004G008082F03LogDown = N3.frac (1125261332945) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1125261332945 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (25749705169 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082F03LogDown - (1 : Rat)) = N3.frac (25749705169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1125261332945 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2224772960721 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082F03LogDown + (1 : Rat)) = N3.frac (2224772960721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25749705169 : Int) * 1099511627776 * (2224772960721 : Int) = (25749705169 : Int) * 1099511627776 * (2224772960721 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082F03LogDown - (1 : Rat)) / (q11EdgeS004G008082F03LogDown + (1 : Rat))) = N3.frac (25749705169) (2224772960721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082F03LogDown = ((q11EdgeS004G008082F03LogDown - (1 : Rat)) / (q11EdgeS004G008082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082F03LogDown = N3.frac (25749705169) (2224772960721) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt23 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25749705169 : Int) * 2224772960721 = (25749705169 : Int) * 2224772960721 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082F03LogDown = q11EdgeS004G008082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082F03LogH0 : Rat := ((127085086752080943601500717925260054279660058652576166410498455344550825219051648349914573505224250357440517675158943076850988 : Rat) / 127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265)
def q11EdgeS004G008082F03LogH1 : Rat := ((8558890195421422597388536841638150738959752270232684551219596367492761861834348724409858847826806643 : Rat) / 25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665)
def q11EdgeS004G008082F03LogH2 : Rat := ((1037537874414839266131314350912154629871314559047436552510231751803103456608 : Rat) / 5187192982389094651691736632954250318031677855379322508242680629771279847065)
def q11EdgeS004G008082F03LogH3 : Rat := ((29945958480239280634033803643763648858681171455999 : Rat) / 209599868626120508958202353344737406071119282856293)
def q11EdgeS004G008082F03LogH4 : Rat := ((672243573088330125001300 : Rat) / 6049529110478680699693139)
def q11EdgeS004G008082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082F03LogP1 : Rat := ((663047316290425318561 : Rat) / 4949614726755284208839841)
def q11EdgeS004G008082F03LogP2 : Rat := ((439631743639935312024978930213258331110721 : Rat) / 24498685943312786761348327014319956553767188905281)
def q11EdgeS004G008082F03LogP3 : Rat := ((291496647776539368247940903310739683854101396353454363387392481 : Rat) / 121259056731173641208378258952177280161779482333542604088789936799848100321)
def q11EdgeS004G008082F03LogP4 : Rat := ((193276070015889802675097896832367386630474138699881929254846160005189912345561139841 : Rat) / 600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961)
def q11EdgeS004G008082F03LogP5 : Rat := ((128151179527196075220076216805732834300671572550310946831712934061273678823554435991738977508624693888801 : Rat) / 2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201)
def q11EdgeS004G008082F03LogP6 : Rat := ((84970295664959853818559466377374802644637683429812917376346844545018254817453202029951523992903446641593846355762140335335361 : Rat) / 14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041)
theorem q11EdgeS004G008082F03LogH6_exact : hsum (q11EdgeS004G008082F03LogY ^ 2) 6 0 = q11EdgeS004G008082F03LogH6 := by
  have hBridge1 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt2 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge6 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge8 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082F03LogH5_exact : hsum (q11EdgeS004G008082F03LogY ^ 2) 5 1 = q11EdgeS004G008082F03LogH5 := by
  have hBridge1 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt2 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge6 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge8 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (663047316290425318561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4949614726755284208839841 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH6)) = q11EdgeS004G008082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 5 0 q11EdgeS004G008082F03LogH6 q11EdgeS004G008082F03LogH5 q11EdgeS004G008082F03LogH6_exact hBridge32
theorem q11EdgeS004G008082F03LogH4_exact : hsum (q11EdgeS004G008082F03LogY ^ 2) 4 2 = q11EdgeS004G008082F03LogH4 := by
  have hBridge1 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt2 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge6 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge8 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F03LogH4 = N3.frac (672243573088330125001300) (6049529110478680699693139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54445761994308126297238251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (663047316290425318561 : Int) * (1 : Int) * (54445761994308126297238251 : Int) = (663047316290425318561 : Int) * 4949614726755284208839841 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH5) = N3.frac (663047316290425318561) (54445761994308126297238251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54445761994308126297238251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6049529110478680699693139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54445761994308126297238251 + (663047316290425318561 : Int) * 9) * (6049529110478680699693139 : Int) = (672243573088330125001300 : Int) * 9 * 54445761994308126297238251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH5)) = N3.frac (672243573088330125001300) (6049529110478680699693139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6049529110478680699693139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6049529110478680699693139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (672243573088330125001300 : Int) * 6049529110478680699693139 = (672243573088330125001300 : Int) * 6049529110478680699693139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH5)) = q11EdgeS004G008082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 4 1 q11EdgeS004G008082F03LogH5 q11EdgeS004G008082F03LogH4 q11EdgeS004G008082F03LogH5_exact hBridge32
theorem q11EdgeS004G008082F03LogH3_exact : hsum (q11EdgeS004G008082F03LogY ^ 2) 3 3 = q11EdgeS004G008082F03LogH3 := by
  have hBridge1 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt2 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge6 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge8 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F03LogH3 = N3.frac (29945958480239280634033803643763648858681171455999) (209599868626120508958202353344737406071119282856293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F03LogH4 = N3.frac (672243573088330125001300) (6049529110478680699693139) := rfl
  have hInt19 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6049529110478680699693139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29942838375160072708314621906391058010159897550899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (663047316290425318561 : Int) * (672243573088330125001300 : Int) * (29942838375160072708314621906391058010159897550899 : Int) = (445729297029703674168819624655835503039129300 : Int) * 4949614726755284208839841 * 6049529110478680699693139 := rfl
  have hBridge23 : ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH4) = N3.frac (445729297029703674168819624655835503039129300) (29942838375160072708314621906391058010159897550899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29942838375160072708314621906391058010159897550899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (209599868626120508958202353344737406071119282856293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29942838375160072708314621906391058010159897550899 + (445729297029703674168819624655835503039129300 : Int) * 7) * (209599868626120508958202353344737406071119282856293 : Int) = (29945958480239280634033803643763648858681171455999 : Int) * 7 * 29942838375160072708314621906391058010159897550899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH4)) = N3.frac (29945958480239280634033803643763648858681171455999) (209599868626120508958202353344737406071119282856293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209599868626120508958202353344737406071119282856293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (209599868626120508958202353344737406071119282856293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29945958480239280634033803643763648858681171455999 : Int) * 209599868626120508958202353344737406071119282856293 = (29945958480239280634033803643763648858681171455999 : Int) * 209599868626120508958202353344737406071119282856293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH4)) = q11EdgeS004G008082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 3 2 q11EdgeS004G008082F03LogH4 q11EdgeS004G008082F03LogH3 q11EdgeS004G008082F03LogH4_exact hBridge32
theorem q11EdgeS004G008082F03LogH2_exact : hsum (q11EdgeS004G008082F03LogY ^ 2) 2 4 = q11EdgeS004G008082F03LogH2 := by
  have hBridge1 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt2 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge6 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge8 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F03LogH2 = N3.frac (1037537874414839266131314350912154629871314559047436552510231751803103456608) (5187192982389094651691736632954250318031677855379322508242680629771279847065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F03LogH3 = N3.frac (29945958480239280634033803643763648858681171455999) (209599868626120508958202353344737406071119282856293) := rfl
  have hInt19 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (209599868626120508958202353344737406071119282856293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1037438596477818930338347326590850063606335571075864501648536125954255969413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (663047316290425318561 : Int) * (29945958480239280634033803643763648858681171455999 : Int) * (1037438596477818930338347326590850063606335571075864501648536125954255969413 : Int) = (19855587404067158593404864260913252995797594314410172339125169769497439 : Int) * 4949614726755284208839841 * 209599868626120508958202353344737406071119282856293 := rfl
  have hBridge23 : ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH3) = N3.frac (19855587404067158593404864260913252995797594314410172339125169769497439) (1037438596477818930338347326590850063606335571075864501648536125954255969413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1037438596477818930338347326590850063606335571075864501648536125954255969413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5187192982389094651691736632954250318031677855379322508242680629771279847065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1037438596477818930338347326590850063606335571075864501648536125954255969413 + (19855587404067158593404864260913252995797594314410172339125169769497439 : Int) * 5) * (5187192982389094651691736632954250318031677855379322508242680629771279847065 : Int) = (1037537874414839266131314350912154629871314559047436552510231751803103456608 : Int) * 5 * 1037438596477818930338347326590850063606335571075864501648536125954255969413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH3)) = N3.frac (1037537874414839266131314350912154629871314559047436552510231751803103456608) (5187192982389094651691736632954250318031677855379322508242680629771279847065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5187192982389094651691736632954250318031677855379322508242680629771279847065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5187192982389094651691736632954250318031677855379322508242680629771279847065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1037537874414839266131314350912154629871314559047436552510231751803103456608 : Int) * 5187192982389094651691736632954250318031677855379322508242680629771279847065 = (1037537874414839266131314350912154629871314559047436552510231751803103456608 : Int) * 5187192982389094651691736632954250318031677855379322508242680629771279847065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH3)) = q11EdgeS004G008082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 2 3 q11EdgeS004G008082F03LogH3 q11EdgeS004G008082F03LogH2 q11EdgeS004G008082F03LogH3_exact hBridge32
theorem q11EdgeS004G008082F03LogH1_exact : hsum (q11EdgeS004G008082F03LogY ^ 2) 1 5 = q11EdgeS004G008082F03LogH1 := by
  have hBridge1 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt2 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge6 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge8 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F03LogH1 = N3.frac (8558890195421422597388536841638150738959752270232684551219596367492761861834348724409858847826806643) (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F03LogH2 = N3.frac (1037537874414839266131314350912154629871314559047436552510231751803103456608) (5187192982389094651691736632954250318031677855379322508242680629771279847065) := rfl
  have hInt19 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5187192982389094651691736632954250318031677855379322508242680629771279847065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (663047316290425318561 : Int) * (1037537874414839266131314350912154629871314559047436552510231751803103456608 : Int) * (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 : Int) = (687936703180431513675810189256384707534441993075393900069391231044245568103610271661818640501088 : Int) * 4949614726755284208839841 * 5187192982389094651691736632954250318031677855379322508242680629771279847065 := rfl
  have hBridge23 : ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH2) = N3.frac (687936703180431513675810189256384707534441993075393900069391231044245568103610271661818640501088) (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 + (687936703180431513675810189256384707534441993075393900069391231044245568103610271661818640501088 : Int) * 3) * (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 : Int) = (8558890195421422597388536841638150738959752270232684551219596367492761861834348724409858847826806643 : Int) * 3 * 25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH2)) = N3.frac (8558890195421422597388536841638150738959752270232684551219596367492761861834348724409858847826806643) (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8558890195421422597388536841638150738959752270232684551219596367492761861834348724409858847826806643 : Int) * 25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 = (8558890195421422597388536841638150738959752270232684551219596367492761861834348724409858847826806643 : Int) * 25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH2)) = q11EdgeS004G008082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 1 4 q11EdgeS004G008082F03LogH2 q11EdgeS004G008082F03LogH1 q11EdgeS004G008082F03LogH2_exact hBridge32
theorem q11EdgeS004G008082F03LogH0_exact : hsum (q11EdgeS004G008082F03LogY ^ 2) 0 6 = q11EdgeS004G008082F03LogH0 := by
  have hBridge1 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt2 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge6 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge8 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082F03LogH0 = N3.frac (127085086752080943601500717925260054279660058652576166410498455344550825219051648349914573505224250357440517675158943076850988) (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082F03LogH1 = N3.frac (8558890195421422597388536841638150738959752270232684551219596367492761861834348724409858847826806643) (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665) := rfl
  have hInt19 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (663047316290425318561 : Int) * (8558890195421422597388536841638150738959752270232684551219596367492761861834348724409858847826806643 : Int) * (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 : Int) = (5674949174498608153634104163505662749593125112256011794000788266451599998011351546912932789089113830101264929848626000723 : Int) * 4949614726755284208839841 * 25674606776154726497624583094346683062756653484718827471958580928785152848798735342414591087558916665 := rfl
  have hBridge23 : ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH1) = N3.frac (5674949174498608153634104163505662749593125112256011794000788266451599998011351546912932789089113830101264929848626000723) (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 + (5674949174498608153634104163505662749593125112256011794000788266451599998011351546912932789089113830101264929848626000723 : Int) * 1) * (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 : Int) = (127085086752080943601500717925260054279660058652576166410498455344550825219051648349914573505224250357440517675158943076850988 : Int) * 1 * 127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH1)) = N3.frac (127085086752080943601500717925260054279660058652576166410498455344550825219051648349914573505224250357440517675158943076850988) (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127085086752080943601500717925260054279660058652576166410498455344550825219051648349914573505224250357440517675158943076850988 : Int) * 127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 = (127085086752080943601500717925260054279660058652576166410498455344550825219051648349914573505224250357440517675158943076850988 : Int) * 127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082F03LogY ^ 2) * q11EdgeS004G008082F03LogH1)) = q11EdgeS004G008082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 0 5 q11EdgeS004G008082F03LogH1 q11EdgeS004G008082F03LogH0 q11EdgeS004G008082F03LogH1_exact hBridge32
theorem q11EdgeS004G008082F03LogP0_exact : (q11EdgeS004G008082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082F03LogP0 := by
  have hBridge1 : q11EdgeS004G008082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082F03LogP1_exact : (q11EdgeS004G008082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082F03LogP1 := by
  have hBridge1 : q11EdgeS004G008082F03LogP1 = N3.frac (663047316290425318561) (4949614726755284208839841) := rfl
  have hBridge2 : q11EdgeS004G008082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt4 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge8 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge10 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (663047316290425318561 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 1 * 4949614726755284208839841 := rfl
  have hBridge15 : (q11EdgeS004G008082F03LogP0 * (q11EdgeS004G008082F03LogY ^ 2)) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (663047316290425318561 : Int) * 4949614726755284208839841 = (663047316290425318561 : Int) * 4949614726755284208839841 := rfl
  have hBridge19 : (q11EdgeS004G008082F03LogP0 * (q11EdgeS004G008082F03LogY ^ 2)) = q11EdgeS004G008082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 0 q11EdgeS004G008082F03LogP0 q11EdgeS004G008082F03LogP1 q11EdgeS004G008082F03LogP0_exact hBridge19
theorem q11EdgeS004G008082F03LogP2_exact : (q11EdgeS004G008082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082F03LogP2 := by
  have hBridge1 : q11EdgeS004G008082F03LogP2 = N3.frac (439631743639935312024978930213258331110721) (24498685943312786761348327014319956553767188905281) := rfl
  have hBridge2 : q11EdgeS004G008082F03LogP1 = N3.frac (663047316290425318561) (4949614726755284208839841) := rfl
  have hBridge3 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt4 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge8 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge10 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge9.trans hBridge8
  have hInt11 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24498685943312786761348327014319956553767188905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (663047316290425318561 : Int) * (663047316290425318561 : Int) * (24498685943312786761348327014319956553767188905281 : Int) = (439631743639935312024978930213258331110721 : Int) * 4949614726755284208839841 * 4949614726755284208839841 := rfl
  have hBridge15 : (q11EdgeS004G008082F03LogP1 * (q11EdgeS004G008082F03LogY ^ 2)) = N3.frac (439631743639935312024978930213258331110721) (24498685943312786761348327014319956553767188905281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24498685943312786761348327014319956553767188905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24498685943312786761348327014319956553767188905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (439631743639935312024978930213258331110721 : Int) * 24498685943312786761348327014319956553767188905281 = (439631743639935312024978930213258331110721 : Int) * 24498685943312786761348327014319956553767188905281 := rfl
  have hBridge19 : (q11EdgeS004G008082F03LogP1 * (q11EdgeS004G008082F03LogY ^ 2)) = q11EdgeS004G008082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 1 q11EdgeS004G008082F03LogP1 q11EdgeS004G008082F03LogP2 q11EdgeS004G008082F03LogP1_exact hBridge19
theorem q11EdgeS004G008082F03LogP3_exact : (q11EdgeS004G008082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082F03LogP3 := by
  have hBridge1 : q11EdgeS004G008082F03LogP3 = N3.frac (291496647776539368247940903310739683854101396353454363387392481) (121259056731173641208378258952177280161779482333542604088789936799848100321) := rfl
  have hBridge2 : q11EdgeS004G008082F03LogP2 = N3.frac (439631743639935312024978930213258331110721) (24498685943312786761348327014319956553767188905281) := rfl
  have hBridge3 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt4 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge8 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge10 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge9.trans hBridge8
  have hInt11 : (24498685943312786761348327014319956553767188905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121259056731173641208378258952177280161779482333542604088789936799848100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (439631743639935312024978930213258331110721 : Int) * (663047316290425318561 : Int) * (121259056731173641208378258952177280161779482333542604088789936799848100321 : Int) = (291496647776539368247940903310739683854101396353454363387392481 : Int) * 24498685943312786761348327014319956553767188905281 * 4949614726755284208839841 := rfl
  have hBridge15 : (q11EdgeS004G008082F03LogP2 * (q11EdgeS004G008082F03LogY ^ 2)) = N3.frac (291496647776539368247940903310739683854101396353454363387392481) (121259056731173641208378258952177280161779482333542604088789936799848100321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121259056731173641208378258952177280161779482333542604088789936799848100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121259056731173641208378258952177280161779482333542604088789936799848100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (291496647776539368247940903310739683854101396353454363387392481 : Int) * 121259056731173641208378258952177280161779482333542604088789936799848100321 = (291496647776539368247940903310739683854101396353454363387392481 : Int) * 121259056731173641208378258952177280161779482333542604088789936799848100321 := rfl
  have hBridge19 : (q11EdgeS004G008082F03LogP2 * (q11EdgeS004G008082F03LogY ^ 2)) = q11EdgeS004G008082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 2 q11EdgeS004G008082F03LogP2 q11EdgeS004G008082F03LogP3 q11EdgeS004G008082F03LogP2_exact hBridge19
theorem q11EdgeS004G008082F03LogP4_exact : (q11EdgeS004G008082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082F03LogP4 := by
  have hBridge1 : q11EdgeS004G008082F03LogP4 = N3.frac (193276070015889802675097896832367386630474138699881929254846160005189912345561139841) (600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961) := rfl
  have hBridge2 : q11EdgeS004G008082F03LogP3 = N3.frac (291496647776539368247940903310739683854101396353454363387392481) (121259056731173641208378258952177280161779482333542604088789936799848100321) := rfl
  have hBridge3 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt4 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge8 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge10 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge9.trans hBridge8
  have hInt11 : (121259056731173641208378258952177280161779482333542604088789936799848100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (291496647776539368247940903310739683854101396353454363387392481 : Int) * (663047316290425318561 : Int) * (600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961 : Int) = (193276070015889802675097896832367386630474138699881929254846160005189912345561139841 : Int) * 121259056731173641208378258952177280161779482333542604088789936799848100321 * 4949614726755284208839841 := rfl
  have hBridge15 : (q11EdgeS004G008082F03LogP3 * (q11EdgeS004G008082F03LogY ^ 2)) = N3.frac (193276070015889802675097896832367386630474138699881929254846160005189912345561139841) (600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193276070015889802675097896832367386630474138699881929254846160005189912345561139841 : Int) * 600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961 = (193276070015889802675097896832367386630474138699881929254846160005189912345561139841 : Int) * 600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961 := rfl
  have hBridge19 : (q11EdgeS004G008082F03LogP3 * (q11EdgeS004G008082F03LogY ^ 2)) = q11EdgeS004G008082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 3 q11EdgeS004G008082F03LogP3 q11EdgeS004G008082F03LogP4 q11EdgeS004G008082F03LogP3_exact hBridge19
theorem q11EdgeS004G008082F03LogP5_exact : (q11EdgeS004G008082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082F03LogP5 := by
  have hBridge1 : q11EdgeS004G008082F03LogP5 = N3.frac (128151179527196075220076216805732834300671572550310946831712934061273678823554435991738977508624693888801) (2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201) := rfl
  have hBridge2 : q11EdgeS004G008082F03LogP4 = N3.frac (193276070015889802675097896832367386630474138699881929254846160005189912345561139841) (600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961) := rfl
  have hBridge3 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt4 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge8 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge10 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge9.trans hBridge8
  have hInt11 : (600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193276070015889802675097896832367386630474138699881929254846160005189912345561139841 : Int) * (663047316290425318561 : Int) * (2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201 : Int) = (128151179527196075220076216805732834300671572550310946831712934061273678823554435991738977508624693888801 : Int) * 600185612949071528515899345062649733934571120421998564279551242491081495166723683329172259189688961 * 4949614726755284208839841 := rfl
  have hBridge15 : (q11EdgeS004G008082F03LogP4 * (q11EdgeS004G008082F03LogY ^ 2)) = N3.frac (128151179527196075220076216805732834300671572550310946831712934061273678823554435991738977508624693888801) (2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128151179527196075220076216805732834300671572550310946831712934061273678823554435991738977508624693888801 : Int) * 2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201 = (128151179527196075220076216805732834300671572550310946831712934061273678823554435991738977508624693888801 : Int) * 2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201 := rfl
  have hBridge19 : (q11EdgeS004G008082F03LogP4 * (q11EdgeS004G008082F03LogY ^ 2)) = q11EdgeS004G008082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 4 q11EdgeS004G008082F03LogP4 q11EdgeS004G008082F03LogP5 q11EdgeS004G008082F03LogP4_exact hBridge19
theorem q11EdgeS004G008082F03LogP6_exact : (q11EdgeS004G008082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082F03LogP6 := by
  have hBridge1 : q11EdgeS004G008082F03LogP6 = N3.frac (84970295664959853818559466377374802644637683429812917376346844545018254817453202029951523992903446641593846355762140335335361) (14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041) := rfl
  have hBridge2 : q11EdgeS004G008082F03LogP5 = N3.frac (128151179527196075220076216805732834300671572550310946831712934061273678823554435991738977508624693888801) (2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201) := rfl
  have hBridge3 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hInt4 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge8 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge10 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge9.trans hBridge8
  have hInt11 : (2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128151179527196075220076216805732834300671572550310946831712934061273678823554435991738977508624693888801 : Int) * (663047316290425318561 : Int) * (14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041 : Int) = (84970295664959853818559466377374802644637683429812917376346844545018254817453202029951523992903446641593846355762140335335361 : Int) * 2970687548639371441402918842571088149486218674667987515813870366250803539146708397364438818576406366733749994005355454695201 * 4949614726755284208839841 := rfl
  have hBridge15 : (q11EdgeS004G008082F03LogP5 * (q11EdgeS004G008082F03LogY ^ 2)) = N3.frac (84970295664959853818559466377374802644637683429812917376346844545018254817453202029951523992903446641593846355762140335335361) (14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84970295664959853818559466377374802644637683429812917376346844545018254817453202029951523992903446641593846355762140335335361 : Int) * 14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041 = (84970295664959853818559466377374802644637683429812917376346844545018254817453202029951523992903446641593846355762140335335361 : Int) * 14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041 := rfl
  have hBridge19 : (q11EdgeS004G008082F03LogP5 * (q11EdgeS004G008082F03LogY ^ 2)) = q11EdgeS004G008082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03LogY ^ 2) 5 q11EdgeS004G008082F03LogP5 q11EdgeS004G008082F03LogP6 q11EdgeS004G008082F03LogP5_exact hBridge19
def q11EdgeS004G008082F03LogPositive : QI := ⟨((3836069736481 : Rat) / 1099511627776), ((3836069736483 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G008082F03LogPositive_exact : logPos q11EdgeS004G008082F03LogArgument q11EdgeS004G008082F03LogK = q11EdgeS004G008082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082F03LogArgument q11EdgeS004G008082F03LogK q11EdgeS004G008082F03LogDown q11EdgeS004G008082F03LogUp q11EdgeS004G008082F03LogY q11EdgeS004G008082F03LogH0 q11EdgeS004G008082F03LogP6 q11EdgeS004G008082F03LogPositive
    q11EdgeS004G008082F03LogDown_exact q11EdgeS004G008082F03LogUp_exact q11EdgeS004G008082F03LogY_exact q11EdgeS004G008082F03LogH0_exact q11EdgeS004G008082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F03LogDown = N3.frac (1125261332945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082F03LogUp = N3.frac (562630666473) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082F03LogY = N3.frac (25749705169) (2224772960721) := rfl
  have hBridge7 : q11EdgeS004G008082F03LogH0 = N3.frac (127085086752080943601500717925260054279660058652576166410498455344550825219051648349914573505224250357440517675158943076850988) (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265) := rfl
  have hBridge8 : q11EdgeS004G008082F03LogP6 = N3.frac (84970295664959853818559466377374802644637683429812917376346844545018254817453202029951523992903446641593846355762140335335361) (14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1125261332945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1125261332944 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2224772960721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2224772960720 rfl
  have hInt15 : (0 : Int) * 2224772960721 ≤ (25749705169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25749705169 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G008082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25749705169 : Int) * (127085086752080943601500717925260054279660058652576166410498455344550825219051648349914573505224250357440517675158943076850988 : Int) * (282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065 : Int) = (3272403515242872094961960512517279775354183183849083687386616251452096060126229786793765614095903327933136195590076099442566649946356972 : Int) * 2224772960721 * 127079411802906444993347083821096548616910465527463910398704454556284373619053636998367660572435161243610416410229094450850265 := rfl
  have hBridge21 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0) = N3.frac (3272403515242872094961960512517279775354183183849083687386616251452096060126229786793765614095903327933136195590076099442566649946356972) (282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3272403515242872094961960512517279775354183183849083687386616251452096060126229786793765614095903327933136195590076099442566649946356972 : Int) * (282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065 : Int) = (6544807030485744189923921025034559550708366367698167374773232502904192120252459573587531228191806655866272391180152198885133299892713944 : Int) * 1 * 282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0)) = N3.frac (6544807030485744189923921025034559550708366367698167374773232502904192120252459573587531228191806655866272391180152198885133299892713944) (282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32712525086712650021443188098048868705890267428033056782377915238593739317293979908494164453706252646816895302877392655504230738426948901053665698598320869852561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25749705169 : Int) * (84970295664959853818559466377374802644637683429812917376346844545018254817453202029951523992903446641593846355762140335335361 : Int) * (32712525086712650021443188098048868705890267428033056782377915238593739317293979908494164453706252646816895302877392655504230738426948901053665698598320869852561 : Int) = (2187960061495475040049245079511369660308981827144839327268688261317696009272333867726244050179493399304964755905560197927288338490181009 : Int) * 2224772960721 * 14703758839333987544636187540847393924159927046539503690220566631637194464950510140713345707982683496549409923548004691960171682203322499112480303041 := rfl
  have hBridge31 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) = N3.frac (2187960061495475040049245079511369660308981827144839327268688261317696009272333867726244050179493399304964755905560197927288338490181009) (32712525086712650021443188098048868705890267428033056782377915238593739317293979908494164453706252646816895302877392655504230738426948901053665698598320869852561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2224772960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (25749705169 : Int) * (25749705169 : Int) * (4949614726755284208839841 : Int) = (663047316290425318561 : Int) * 2224772960721 * 2224772960721 := rfl
  have hBridge36 : (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) = N3.frac (663047316290425318561) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G008082F03LogY ^ 2) = (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogY) := pow_two q11EdgeS004G008082F03LogY
  have hBridge38 : (q11EdgeS004G008082F03LogY ^ 2) = N3.frac (663047316290425318561) (4949614726755284208839841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4949614726755284208839841 - (663047316290425318561 : Int) * 1) * (4949614726755284208839841 : Int) = (4948951679438993783521280 : Int) * 1 * 4949614726755284208839841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2)) = N3.frac (4948951679438993783521280) (4949614726755284208839841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32712525086712650021443188098048868705890267428033056782377915238593739317293979908494164453706252646816895302877392655504230738426948901053665698598320869852561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4949614726755284208839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32708142937158547885247907071665682506136144723871571397372092606339250199561887373137095206486829751105017509002153637835913126911225707625959407536227357818880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4948951679438993783521280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2187960061495475040049245079511369660308981827144839327268688261317696009272333867726244050179493399304964755905560197927288338490181009 : Int) * 4949614726755284208839841 * (32708142937158547885247907071665682506136144723871571397372092606339250199561887373137095206486829751105017509002153637835913126911225707625959407536227357818880 : Int) = (2187960061495475040049245079511369660308981827144839327268688261317696009272333867726244050179493399304964755905560197927288338490181009 : Int) * 32712525086712650021443188098048868705890267428033056782377915238593739317293979908494164453706252646816895302877392655504230738426948901053665698598320869852561 * (4948951679438993783521280 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2))) = N3.frac (2187960061495475040049245079511369660308981827144839327268688261317696009272333867726244050179493399304964755905560197927288338490181009) (32708142937158547885247907071665682506136144723871571397372092606339250199561887373137095206486829751105017509002153637835913126911225707625959407536227357818880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32708142937158547885247907071665682506136144723871571397372092606339250199561887373137095206486829751105017509002153637835913126911225707625959407536227357818880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16354071468579273942623953535832841253068072361935785698686046303169625099780943686568547603243414875552508754501076818917956563455612853812979703768113678909440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2187960061495475040049245079511369660308981827144839327268688261317696009272333867726244050179493399304964755905560197927288338490181009 : Int) * (16354071468579273942623953535832841253068072361935785698686046303169625099780943686568547603243414875552508754501076818917956563455612853812979703768113678909440 : Int) = (2187960061495475040049245079511369660308981827144839327268688261317696009272333867726244050179493399304964755905560197927288338490181009 : Int) * 1 * 32708142937158547885247907071665682506136144723871571397372092606339250199561887373137095206486829751105017509002153637835913126911225707625959407536227357818880 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2)))) = N3.frac (2187960061495475040049245079511369660308981827144839327268688261317696009272333867726244050179493399304964755905560197927288338490181009) (16354071468579273942623953535832841253068072361935785698686046303169625099780943686568547603243414875552508754501076818917956563455612853812979703768113678909440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G008082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G008082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G008082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G008082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((562630666473 : Int) * 1099511627776 - (1125261332945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G008082F03LogUp - q11EdgeS004G008082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1125261332945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1125261332945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1125261332945 : Int) = (1 : Int) * 1099511627776 * (1125261332945 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G008082F03LogUp - q11EdgeS004G008082F03LogDown) / q11EdgeS004G008082F03LogDown) = N3.frac (1) (1125261332945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16354071468579273942623953535832841253068072361935785698686046303169625099780943686568547603243414875552508754501076818917956563455612853812979703768113678909440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6544807030485744189923921025034559550708366367698167374773232502904192120252459573587531228191806655866272391180152198885133299892713944 : Int) * 16354071468579273942623953535832841253068072361935785698686046303169625099780943686568547603243414875552508754501076818917956563455612853812979703768113678909440 - (2187960061495475040049245079511369660308981827144839327268688261317696009272333867726244050179493399304964755905560197927288338490181009 : Int) * 282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065) * (251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376 : Int) = (5830188074122780349103223228558710818328447308953998379074321314061839826701363286523807092129529150667702358583176884591180968286647050960067364936254385023559 : Int) * 282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065 * 16354071468579273942623953535832841253068072361935785698686046303169625099780943686568547603243414875552508754501076818917956563455612853812979703768113678909440 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2))))) = N3.frac (5830188074122780349103223228558710818328447308953998379074321314061839826701363286523807092129529150667702358583176884591180968286647050960067364936254385023559) (251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G008082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5830188074122780349103223228558710818328447308953998379074321314061839826701363286523807092129529150667702358583176884591180968286647050960067364936254385023559 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376) * (24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000 : Int) = (83797944528244353521533737661769651355165859847182685626850163796106071159020506459674458681523789758870182852441580483606121398722775047654906619476786104473115292774428914071 : Int) * 251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2))))) + ((q11EdgeS004G008082F03LogK : Rat) * L2.lo)) = N3.frac (83797944528244353521533737661769651355165859847182685626850163796106071159020506459674458681523789758870182852441580483606121398722775047654906619476786104473115292774428914071) (24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16354071468579273942623953535832841253068072361935785698686046303169625099780943686568547603243414875552508754501076818917956563455612853812979703768113678909440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1259263503080604093582044422259128776486241571869055498798825565344061132683132663865778165449742945417543174096582915056682655386082189743599437190144753276026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6544807030485744189923921025034559550708366367698167374773232502904192120252459573587531228191806655866272391180152198885133299892713944 : Int) * 16354071468579273942623953535832841253068072361935785698686046303169625099780943686568547603243414875552508754501076818917956563455612853812979703768113678909440 + (2187960061495475040049245079511369660308981827144839327268688261317696009272333867726244050179493399304964755905560197927288338490181009 : Int) * 282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065) * (1259263503080604093582044422259128776486241571869055498798825565344061132683132663865778165449742945417543174096582915056682655386082189743599437190144753276026880 : Int) = (29150940370613901745516453088643024394798404128512236646299294153510579438763215810611278385833073692754141634499612064939397806005644711070817627085399412993181 : Int) * 282722839243435364140821518820232326347238413999306290876201968925836184233288905762961607655834951360750178460461066971312895679897441065 * 16354071468579273942623953535832841253068072361935785698686046303169625099780943686568547603243414875552508754501076818917956563455612853812979703768113678909440 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2))))) = N3.frac (29150940370613901745516453088643024394798404128512236646299294153510579438763215810611278385833073692754141634499612064939397806005644711070817627085399412993181) (1259263503080604093582044422259128776486241571869055498798825565344061132683132663865778165449742945417543174096582915056682655386082189743599437190144753276026880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1259263503080604093582044422259128776486241571869055498798825565344061132683132663865778165449742945417543174096582915056682655386082189743599437190144753276026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1125261332945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((29150940370613901745516453088643024394798404128512236646299294153510579438763215810611278385833073692754141634499612064939397806005644711070817627085399412993181 : Int) * 1125261332945 + (1 : Int) * 1259263503080604093582044422259128776486241571869055498798825565344061132683132663865778165449742945417543174096582915056682655386082189743599437190144753276026880) * (251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376 : Int) = (5830188074346597424517212050203681815810184855972921429020547199833700517943654427589005837303706103350696211587560007727071271009922376616036887256682810054073 : Int) * 1259263503080604093582044422259128776486241571869055498798825565344061132683132663865778165449742945417543174096582915056682655386082189743599437190144753276026880 * 1125261332945 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2))))) + ((q11EdgeS004G008082F03LogUp - q11EdgeS004G008082F03LogDown) / q11EdgeS004G008082F03LogDown)) = N3.frac (5830188074346597424517212050203681815810184855972921429020547199833700517943654427589005837303706103350696211587560007727071271009922376616036887256682810054073) (251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G008082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5830188074346597424517212050203681815810184855972921429020547199833700517943654427589005837303706103350696211587560007727071271009922376616036887256682810054073 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376) * (24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000 : Int) = (83797944528265698381293378577137309502125525333449589678290638063840686121602247478580981420729847270824373299147792152436366748303526298943573552317754295121586499171499298409 : Int) * 251852700616120818716408884451825755297248314373811099759765113068812226536626532773155633089948589083508634819316583011336531077216437948719887438028950655205376 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2))))) + ((q11EdgeS004G008082F03LogUp - q11EdgeS004G008082F03LogDown) / q11EdgeS004G008082F03LogDown)) + ((q11EdgeS004G008082F03LogK : Rat) * L2.hi)) = N3.frac (83797944528265698381293378577137309502125525333449589678290638063840686121602247478580981420729847270824373299147792152436366748303526298943573552317754295121586499171499298409) (24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3836069736481 : Int) * 24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000 ≤ (83797944528244353521533737661769651355165859847182685626850163796106071159020506459674458681523789758870182852441580483606121398722775047654906619476786104473115292774428914071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12876733917184381857270238620063708769871810968792485267714025457204289854829561914630037646098360824312324320159281978993429570230706344602590991069469722531146499005240836096 rfl
  have hInt114 : (83797944528244353521533737661769651355165859847182685626850163796106071159020506459674458681523789758870182852441580483606121398722775047654906619476786104473115292774428914071 : Int) * 1099511627776 < ((3836069736481 : Int)+1) * 24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11141811292330314141532793725882198374412276629417954391382226323192383971066370547409493402671455486904853530498808899620665266692553194879514973403200895068853500994759163903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2))))) + ((q11EdgeS004G008082F03LogK : Rat) * L2.lo))) = N3.frac (3836069736481) 1099511627776 := root129_rdn_cert (3836069736481 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3836069736483 : Int)-1) * 24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000 < (83797944528265698381293378577137309502125525333449589678290638063840686121602247478580981420729847270824373299147792152436366748303526298943573552317754295121586499171499298409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12327110206642908823611668942847425847357970565907145294945907165663015182913238021001135445553061315350516115449697239365302194658443794198692466334876256440468980121557008383 rfl
  have hInt118 : (83797944528265698381293378577137309502125525333449589678290638063840686121602247478580981420729847270824373299147792152436366748303526298943573552317754295121586499171499298409 : Int) * 1099511627776 ≤ (3836069736483 : Int) * 24018545209514695998803032345945907144284087598210439659096251780396673825895932462039531048769816311217177850658090878614094836923259539482105964472670617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11691435002871787175191363403098481296926117032303294364150344614733658642982694441038395603216754995866661735208393639248792642264815745283413498137794361159531019878442991616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2))))) + ((q11EdgeS004G008082F03LogUp - q11EdgeS004G008082F03LogDown) / q11EdgeS004G008082F03LogDown)) + ((q11EdgeS004G008082F03LogK : Rat) * L2.hi))) = N3.frac (3836069736483) 1099511627776 := root129_rup_cert (3836069736483 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G008082F03LogPositive.lo = N3.frac (3836069736481) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G008082F03LogPositive.hi = N3.frac (3836069736483) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3836069736481 : Int) * 1099511627776 = (3836069736481 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2))))) + ((q11EdgeS004G008082F03LogK : Rat) * L2.lo))) = q11EdgeS004G008082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3836069736483 : Int) * 1099511627776 = (3836069736483 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082F03LogY * q11EdgeS004G008082F03LogP6) / ((1 : Rat) - (q11EdgeS004G008082F03LogY ^ 2))))) + ((q11EdgeS004G008082F03LogUp - q11EdgeS004G008082F03LogDown) / q11EdgeS004G008082F03LogDown)) + ((q11EdgeS004G008082F03LogK : Rat) * L2.hi))) = q11EdgeS004G008082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G008082F03LogValue : QI := ⟨((3836069736481 : Rat) / 1099511627776), ((3836069736483 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G008082F03LogValue_exact : logI q11EdgeS004G008082F03LogArgument = q11EdgeS004G008082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082F03LogArgument q11EdgeS004G008082F03LogK q11EdgeS004G008082F03LogPositive q11EdgeS004G008082F03LogValue q11EdgeS004G008082F03LogK_exact q11EdgeS004G008082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F03LogArgument = N3.frac (239259842900267549937501133677301421453641) (7305774546168377558641876159116025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7305774546168377558641876159116025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7305774546168377558641876159116024999999 rfl
  have hInt7 : (0 : Int) * 7305774546168377558641876159116025000000 < (239259842900267549937501133677301421453641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239259842900267549937501133677301421453640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082F03LogPositive.lo = N3.frac (3836069736481) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G008082F03LogPositive.hi = N3.frac (3836069736483) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G008082F03LogValue.lo = N3.frac (3836069736481) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G008082F03LogValue.hi = N3.frac (3836069736483) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3836069736481 : Int) * 1099511627776 = (3836069736481 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G008082F03LogPositive.lo = q11EdgeS004G008082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3836069736483 : Int) * 1099511627776 = (3836069736483 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G008082F03LogPositive.hi = q11EdgeS004G008082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082F03AtanMagnitude : Rat := ((486054589792308601629 : Rat) / 54870562618750000000)
def q11EdgeS004G008082F03AtanReduced : Rat := ((54870562618750000000 : Rat) / 486054589792308601629)
def q11EdgeS004G008082F03AtanRatio : Rat := ((54870562618750000000 : Rat) / 486054589792308601629)
def q11EdgeS004G008082F03AtanDown : Rat := ((124123550911 : Rat) / 1099511627776)
def q11EdgeS004G008082F03AtanUp : Rat := ((1939430483 : Rat) / 17179869184)
def q11EdgeS004G008082F03AtanIndex : Nat := 0
theorem q11EdgeS004G008082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082F03AtanArgument = q11EdgeS004G008082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082F03AtanArgument = N3.frac (486054589792308601629) (54870562618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (0 : Int) * 54870562618750000000 ≤ (486054589792308601629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486054589792308601629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082F03AtanMagnitude = N3.frac (486054589792308601629) (54870562618750000000) := rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (486054589792308601629 : Int) * 54870562618750000000 = (486054589792308601629 : Int) * 54870562618750000000 := rfl
  have hBridge11 : q11EdgeS004G008082F03AtanArgument = q11EdgeS004G008082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082F03AtanMagnitude = q11EdgeS004G008082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G008082F03AtanMagnitude = N3.frac (486054589792308601629) (54870562618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt5 : (1 : Int) * 54870562618750000000 < (486054589792308601629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431184027173558601628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54870562618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54870562618750000000 * (486054589792308601629 : Int) = (54870562618750000000 : Int) * 1 * (486054589792308601629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082F03AtanMagnitude) = N3.frac (54870562618750000000) (486054589792308601629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082F03AtanReduced = N3.frac (54870562618750000000) (486054589792308601629) := rfl
  have hInt14 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54870562618750000000 : Int) * 486054589792308601629 = (54870562618750000000 : Int) * 486054589792308601629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082F03AtanMagnitude) = q11EdgeS004G008082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082F03AtanIndex_exact : atIdx q11EdgeS004G008082F03AtanReduced = q11EdgeS004G008082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G008082F03AtanReduced = N3.frac (54870562618750000000) (486054589792308601629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (486054589792308601629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486054589792308601628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54870562618750000000 : Int) * 8 < (1 : Int) * 486054589792308601629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47090088842308601628 rfl
  have hBridge13 : q11EdgeS004G008082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G008082F03AtanIndex]
theorem q11EdgeS004G008082F03AtanRatio_exact : (q11EdgeS004G008082F03AtanReduced - (q11EdgeS004G008082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082F03AtanReduced * ((q11EdgeS004G008082F03AtanIndex : Rat) / 4)) = q11EdgeS004G008082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G008082F03AtanReduced = N3.frac (54870562618750000000) (486054589792308601629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G008082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G008082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G008082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54870562618750000000 : Int) * 1 - (0 : Int) * 486054589792308601629) * (486054589792308601629 : Int) = (54870562618750000000 : Int) * 486054589792308601629 * 1 := rfl
  have hBridge16 : (q11EdgeS004G008082F03AtanReduced - ((q11EdgeS004G008082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (54870562618750000000) (486054589792308601629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54870562618750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 486054589792308601629 * 1 := rfl
  have hBridge22 : (q11EdgeS004G008082F03AtanReduced * ((q11EdgeS004G008082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082F03AtanReduced * ((q11EdgeS004G008082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54870562618750000000 : Int) * 1 * (486054589792308601629 : Int) = (54870562618750000000 : Int) * 486054589792308601629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082F03AtanReduced - ((q11EdgeS004G008082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082F03AtanReduced * ((q11EdgeS004G008082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54870562618750000000) (486054589792308601629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082F03AtanRatio = N3.frac (54870562618750000000) (486054589792308601629) := rfl
  have hInt35 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (486054589792308601629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54870562618750000000 : Int) * 486054589792308601629 = (54870562618750000000 : Int) * 486054589792308601629 := rfl
  have hBridge38 : ((q11EdgeS004G008082F03AtanReduced - ((q11EdgeS004G008082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082F03AtanReduced * ((q11EdgeS004G008082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082F03AtanDown_exact : rdn q11EdgeS004G008082F03AtanRatio = q11EdgeS004G008082F03AtanDown := by
  have hBridge1 : q11EdgeS004G008082F03AtanRatio = N3.frac (54870562618750000000) (486054589792308601629) := rfl
  have hInt2 : 0 < (486054589792308601629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124123550911 : Int) * 486054589792308601629 ≤ (54870562618750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315912167879600965981 rfl
  have hInt4 : (54870562618750000000 : Int) * 1099511627776 < ((124123550911 : Int)+1) * 486054589792308601629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170142421912707635647 rfl
  have hBridge5 : (rdn q11EdgeS004G008082F03AtanRatio) = N3.frac (124123550911) 1099511627776 := root129_rdn_cert (124123550911 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124123550911 : Int) * 1099511627776 = (124123550911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082F03AtanRatio) = q11EdgeS004G008082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082F03AtanUp_exact : rup q11EdgeS004G008082F03AtanRatio = q11EdgeS004G008082F03AtanUp := by
  have hBridge1 : q11EdgeS004G008082F03AtanRatio = N3.frac (54870562618750000000) (486054589792308601629) := rfl
  have hInt2 : 0 < (486054589792308601629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124123550912 : Int)-1) * 486054589792308601629 < (54870562618750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315912167879600965980 rfl
  have hInt4 : (54870562618750000000 : Int) * 1099511627776 ≤ (124123550912 : Int) * 486054589792308601629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170142421912707635648 rfl
  have hBridge5 : (rup q11EdgeS004G008082F03AtanRatio) = N3.frac (124123550912) 1099511627776 := root129_rup_cert (124123550912 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082F03AtanUp = N3.frac (1939430483) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124123550912 : Int) * 17179869184 = (1939430483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082F03AtanRatio) = q11EdgeS004G008082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082F03AtanH0 : Rat := ((8909774621664740464102821309961695684168327348916086525523053524874089941528809796825107144851727973347060785216178860187973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G008082F03AtanH1 : Rat := ((2448370767405241776924615190059402781277912728482911004089398646114565916584116635969888034220212027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G008082F03AtanH2 : Rat := ((1213388500136905508276915648910524232276556304289425941129095427758394138693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G008082F03AtanH3 : Rat := ((143269452277921341133803690113788686118999591236415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G008082F03AtanH4 : Rat := ((13159524112744120441398647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G008082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082F03AtanP1 : Rat := ((15406655890755608929921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G008082F03AtanP2 : Rat := ((237365045736154505641978888624356358689066241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G008082F03AtanP3 : Rat := ((3657001580150399348508377205389752316226177828429226882724695896961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G008082F03AtanP4 : Rat := ((56342164937326720259245601751726997716095964393959451234824038946509957777832840485870081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G008082F03AtanP5 : Rat := ((868044347329588838494214506310288147881054597493410942401635770972646810100599260661139908867367267625039593601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G008082F03AtanP6 : Rat := ((13373660557222517710274832130724361777211392963297011599943586107526832176430746581335784372774494820075861406442710754276108329035521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G008082F03AtanH6_exact : hsum (-q11EdgeS004G008082F03AtanDown ^ 2) 6 0 = q11EdgeS004G008082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge8 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (-15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082F03AtanH5_exact : hsum (-q11EdgeS004G008082F03AtanDown ^ 2) 5 1 = q11EdgeS004G008082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge8 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (-15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15406655890755608929921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH6)) = q11EdgeS004G008082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F03AtanDown ^ 2) 5 0 q11EdgeS004G008082F03AtanH6 q11EdgeS004G008082F03AtanH5 q11EdgeS004G008082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e5e30d321f8bbfe : q11EdgeS004G008082F03AtanH4 = N3.frac (13159524112744120441398647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanH4_exact : hsum (-q11EdgeS004G008082F03AtanDown ^ 2) 4 2 = q11EdgeS004G008082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge8 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (-15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F03AtanH4 = N3.frac (13159524112744120441398647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e5e30d321f8bbfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15406655890755608929921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15406655890755608929921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH5) = N3.frac (-15406655890755608929921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15406655890755608929921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13159524112744120441398647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH5)) = N3.frac (13159524112744120441398647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13159524112744120441398647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13159524112744120441398647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH5)) = q11EdgeS004G008082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F03AtanDown ^ 2) 4 1 q11EdgeS004G008082F03AtanH5 q11EdgeS004G008082F03AtanH4 q11EdgeS004G008082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8da73cf877829799 : q11EdgeS004G008082F03AtanH3 = N3.frac (143269452277921341133803690113788686118999591236415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanH3_exact : hsum (-q11EdgeS004G008082F03AtanDown ^ 2) 3 3 = q11EdgeS004G008082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge8 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (-15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F03AtanH3 = N3.frac (143269452277921341133803690113788686118999591236415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8da73cf877829799
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F03AtanH4 = N3.frac (13159524112744120441398647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e5e30d321f8bbfe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15406655890755608929921 : Int) * (13159524112744120441398647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-202744259691149681194444046446190403848247216887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH4) = N3.frac (-202744259691149681194444046446190403848247216887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-202744259691149681194444046446190403848247216887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143269452277921341133803690113788686118999591236415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH4)) = N3.frac (143269452277921341133803690113788686118999591236415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143269452277921341133803690113788686118999591236415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143269452277921341133803690113788686118999591236415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH4)) = q11EdgeS004G008082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F03AtanDown ^ 2) 3 2 q11EdgeS004G008082F03AtanH4 q11EdgeS004G008082F03AtanH3 q11EdgeS004G008082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_63d5b8d5af84f1f8 : q11EdgeS004G008082F03AtanH2 = N3.frac (1213388500136905508276915648910524232276556304289425941129095427758394138693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanH2_exact : hsum (-q11EdgeS004G008082F03AtanDown ^ 2) 2 4 = q11EdgeS004G008082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge8 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (-15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F03AtanH2 = N3.frac (1213388500136905508276915648910524232276556304289425941129095427758394138693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63d5b8d5af84f1f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F03AtanH3 = N3.frac (143269452277921341133803690113788686118999591236415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8da73cf877829799
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15406655890755608929921 : Int) * (143269452277921341133803690113788686118999591236415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2207303150902966424861903820863659838378007249075599369835533947478273215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH3) = N3.frac (-2207303150902966424861903820863659838378007249075599369835533947478273215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2207303150902966424861903820863659838378007249075599369835533947478273215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213388500136905508276915648910524232276556304289425941129095427758394138693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH3)) = N3.frac (1213388500136905508276915648910524232276556304289425941129095427758394138693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213388500136905508276915648910524232276556304289425941129095427758394138693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213388500136905508276915648910524232276556304289425941129095427758394138693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH3)) = q11EdgeS004G008082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F03AtanDown ^ 2) 2 3 q11EdgeS004G008082F03AtanH3 q11EdgeS004G008082F03AtanH2 q11EdgeS004G008082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2da546c84c0a0f03 : q11EdgeS004G008082F03AtanH1 = N3.frac (2448370767405241776924615190059402781277912728482911004089398646114565916584116635969888034220212027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanH1_exact : hsum (-q11EdgeS004G008082F03AtanDown ^ 2) 1 5 = q11EdgeS004G008082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge8 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (-15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F03AtanH1 = N3.frac (2448370767405241776924615190059402781277912728482911004089398646114565916584116635969888034220212027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2da546c84c0a0f03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F03AtanH2 = N3.frac (1213388500136905508276915648910524232276556304289425941129095427758394138693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63d5b8d5af84f1f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15406655890755608929921 : Int) * (1213388500136905508276915648910524232276556304289425941129095427758394138693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18694259083409368241634880566429911088210994839022945199434410920097866692523199306633176191533253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH2) = N3.frac (-18694259083409368241634880566429911088210994839022945199434410920097866692523199306633176191533253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18694259083409368241634880566429911088210994839022945199434410920097866692523199306633176191533253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448370767405241776924615190059402781277912728482911004089398646114565916584116635969888034220212027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH2)) = N3.frac (2448370767405241776924615190059402781277912728482911004089398646114565916584116635969888034220212027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448370767405241776924615190059402781277912728482911004089398646114565916584116635969888034220212027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448370767405241776924615190059402781277912728482911004089398646114565916584116635969888034220212027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH2)) = q11EdgeS004G008082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F03AtanDown ^ 2) 1 4 q11EdgeS004G008082F03AtanH2 q11EdgeS004G008082F03AtanH1 q11EdgeS004G008082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b404b46b14fa306f : q11EdgeS004G008082F03AtanH0 = N3.frac (8909774621664740464102821309961695684168327348916086525523053524874089941528809796825107144851727973347060785216178860187973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanH0_exact : hsum (-q11EdgeS004G008082F03AtanDown ^ 2) 0 6 = q11EdgeS004G008082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge8 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (-15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082F03AtanH0 = N3.frac (8909774621664740464102821309961695684168327348916086525523053524874089941528809796825107144851727973347060785216178860187973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b404b46b14fa306f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082F03AtanH1 = N3.frac (2448370767405241776924615190059402781277912728482911004089398646114565916584116635969888034220212027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2da546c84c0a0f03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15406655890755608929921 : Int) * (2448370767405241776924615190059402781277912728482911004089398646114565916584116635969888034220212027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-37721205906397799054938621028740460384103223237172946435181145539254068759544942566614004263949612578343705669391204359867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH1) = N3.frac (-37721205906397799054938621028740460384103223237172946435181145539254068759544942566614004263949612578343705669391204359867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-37721205906397799054938621028740460384103223237172946435181145539254068759544942566614004263949612578343705669391204359867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8909774621664740464102821309961695684168327348916086525523053524874089941528809796825107144851727973347060785216178860187973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH1)) = N3.frac (8909774621664740464102821309961695684168327348916086525523053524874089941528809796825107144851727973347060785216178860187973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8909774621664740464102821309961695684168327348916086525523053524874089941528809796825107144851727973347060785216178860187973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8909774621664740464102821309961695684168327348916086525523053524874089941528809796825107144851727973347060785216178860187973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082F03AtanDown ^ 2)) * q11EdgeS004G008082F03AtanH1)) = q11EdgeS004G008082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082F03AtanDown ^ 2) 0 5 q11EdgeS004G008082F03AtanH1 q11EdgeS004G008082F03AtanH0 q11EdgeS004G008082F03AtanH1_exact hBridge33
theorem q11EdgeS004G008082F03AtanP0_exact : (q11EdgeS004G008082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G008082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a28efb7cc1647b20 : q11EdgeS004G008082F03AtanP1 = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanP1_exact : (q11EdgeS004G008082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G008082F03AtanP1 = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a28efb7cc1647b20
  have hBridge2 : q11EdgeS004G008082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge10 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15406655890755608929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F03AtanP0 * (q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15406655890755608929921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15406655890755608929921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F03AtanP0 * (q11EdgeS004G008082F03AtanDown ^ 2)) = q11EdgeS004G008082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03AtanDown ^ 2) 0 q11EdgeS004G008082F03AtanP0 q11EdgeS004G008082F03AtanP1 q11EdgeS004G008082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f4f24b4ca8e4850b : q11EdgeS004G008082F03AtanP2 = N3.frac (237365045736154505641978888624356358689066241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanP2_exact : (q11EdgeS004G008082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G008082F03AtanP2 = N3.frac (237365045736154505641978888624356358689066241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4f24b4ca8e4850b
  have hBridge2 : q11EdgeS004G008082F03AtanP1 = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a28efb7cc1647b20
  have hBridge3 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge10 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15406655890755608929921 : Int) * (15406655890755608929921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (237365045736154505641978888624356358689066241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F03AtanP1 * (q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (237365045736154505641978888624356358689066241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237365045736154505641978888624356358689066241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (237365045736154505641978888624356358689066241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F03AtanP1 * (q11EdgeS004G008082F03AtanDown ^ 2)) = q11EdgeS004G008082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03AtanDown ^ 2) 1 q11EdgeS004G008082F03AtanP1 q11EdgeS004G008082F03AtanP2 q11EdgeS004G008082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_983f65e146411428 : q11EdgeS004G008082F03AtanP3 = N3.frac (3657001580150399348508377205389752316226177828429226882724695896961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanP3_exact : (q11EdgeS004G008082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G008082F03AtanP3 = N3.frac (3657001580150399348508377205389752316226177828429226882724695896961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_983f65e146411428
  have hBridge2 : q11EdgeS004G008082F03AtanP2 = N3.frac (237365045736154505641978888624356358689066241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4f24b4ca8e4850b
  have hBridge3 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge10 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237365045736154505641978888624356358689066241 : Int) * (15406655890755608929921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3657001580150399348508377205389752316226177828429226882724695896961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F03AtanP2 * (q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (3657001580150399348508377205389752316226177828429226882724695896961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3657001580150399348508377205389752316226177828429226882724695896961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3657001580150399348508377205389752316226177828429226882724695896961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F03AtanP2 * (q11EdgeS004G008082F03AtanDown ^ 2)) = q11EdgeS004G008082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03AtanDown ^ 2) 2 q11EdgeS004G008082F03AtanP2 q11EdgeS004G008082F03AtanP3 q11EdgeS004G008082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ced31a175b60816f : q11EdgeS004G008082F03AtanP4 = N3.frac (56342164937326720259245601751726997716095964393959451234824038946509957777832840485870081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanP4_exact : (q11EdgeS004G008082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G008082F03AtanP4 = N3.frac (56342164937326720259245601751726997716095964393959451234824038946509957777832840485870081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ced31a175b60816f
  have hBridge2 : q11EdgeS004G008082F03AtanP3 = N3.frac (3657001580150399348508377205389752316226177828429226882724695896961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_983f65e146411428
  have hBridge3 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge10 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3657001580150399348508377205389752316226177828429226882724695896961 : Int) * (15406655890755608929921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (56342164937326720259245601751726997716095964393959451234824038946509957777832840485870081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F03AtanP3 * (q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (56342164937326720259245601751726997716095964393959451234824038946509957777832840485870081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56342164937326720259245601751726997716095964393959451234824038946509957777832840485870081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (56342164937326720259245601751726997716095964393959451234824038946509957777832840485870081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F03AtanP3 * (q11EdgeS004G008082F03AtanDown ^ 2)) = q11EdgeS004G008082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03AtanDown ^ 2) 3 q11EdgeS004G008082F03AtanP3 q11EdgeS004G008082F03AtanP4 q11EdgeS004G008082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_19fb326f2386eb1b : q11EdgeS004G008082F03AtanP5 = N3.frac (868044347329588838494214506310288147881054597493410942401635770972646810100599260661139908867367267625039593601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanP5_exact : (q11EdgeS004G008082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G008082F03AtanP5 = N3.frac (868044347329588838494214506310288147881054597493410942401635770972646810100599260661139908867367267625039593601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19fb326f2386eb1b
  have hBridge2 : q11EdgeS004G008082F03AtanP4 = N3.frac (56342164937326720259245601751726997716095964393959451234824038946509957777832840485870081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ced31a175b60816f
  have hBridge3 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge10 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56342164937326720259245601751726997716095964393959451234824038946509957777832840485870081 : Int) * (15406655890755608929921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (868044347329588838494214506310288147881054597493410942401635770972646810100599260661139908867367267625039593601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F03AtanP4 * (q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (868044347329588838494214506310288147881054597493410942401635770972646810100599260661139908867367267625039593601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (868044347329588838494214506310288147881054597493410942401635770972646810100599260661139908867367267625039593601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (868044347329588838494214506310288147881054597493410942401635770972646810100599260661139908867367267625039593601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F03AtanP4 * (q11EdgeS004G008082F03AtanDown ^ 2)) = q11EdgeS004G008082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03AtanDown ^ 2) 4 q11EdgeS004G008082F03AtanP4 q11EdgeS004G008082F03AtanP5 q11EdgeS004G008082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ba97408bd626575e : q11EdgeS004G008082F03AtanP6 = N3.frac (13373660557222517710274832130724361777211392963297011599943586107526832176430746581335784372774494820075861406442710754276108329035521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanP6_exact : (q11EdgeS004G008082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G008082F03AtanP6 = N3.frac (13373660557222517710274832130724361777211392963297011599943586107526832176430746581335784372774494820075861406442710754276108329035521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ba97408bd626575e
  have hBridge2 : q11EdgeS004G008082F03AtanP5 = N3.frac (868044347329588838494214506310288147881054597493410942401635770972646810100599260661139908867367267625039593601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19fb326f2386eb1b
  have hBridge3 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124123550911 : Int) * (124123550911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15406655890755608929921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082F03AtanDown ^ 2) = (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanDown) := pow_two q11EdgeS004G008082F03AtanDown
  have hBridge10 : (q11EdgeS004G008082F03AtanDown ^ 2) = N3.frac (15406655890755608929921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (868044347329588838494214506310288147881054597493410942401635770972646810100599260661139908867367267625039593601 : Int) * (15406655890755608929921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13373660557222517710274832130724361777211392963297011599943586107526832176430746581335784372774494820075861406442710754276108329035521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082F03AtanP5 * (q11EdgeS004G008082F03AtanDown ^ 2)) = N3.frac (13373660557222517710274832130724361777211392963297011599943586107526832176430746581335784372774494820075861406442710754276108329035521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13373660557222517710274832130724361777211392963297011599943586107526832176430746581335784372774494820075861406442710754276108329035521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13373660557222517710274832130724361777211392963297011599943586107526832176430746581335784372774494820075861406442710754276108329035521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082F03AtanP5 * (q11EdgeS004G008082F03AtanDown ^ 2)) = q11EdgeS004G008082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082F03AtanDown ^ 2) 5 q11EdgeS004G008082F03AtanP5 q11EdgeS004G008082F03AtanP6 q11EdgeS004G008082F03AtanP5_exact hBridge19
def q11EdgeS004G008082F03AtanSeries : QI := ⟨((17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649 : Rat) / (45045 * 2 ^ 520)), ((17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G008082F03AtanShifted : QI := ⟨((17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649 : Rat) / (45045 * 2 ^ 520)), ((17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G008082F03AtanPositive : QI := ⟨((4300766607718945320059737307210882781441594701843007615863910955492979804419583849120102538198766181329697741030715577846632778223010821462001643966030275249721325529681155557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4300766607721846833518842587710875284261642604739672911365248671461681266396915608257354203776121339918481567521518874117463436396874639244405013539312714200681360715703593499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G008082F03AtanValue : QI := ⟨((1603508560229 : Rat) / 1099511627776), ((1603508560231 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f41995fff16ba518 : q11EdgeS004G008082F03AtanSeries.lo = N3.frac (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e662f43e5bb07c3b : q11EdgeS004G008082F03AtanSeries.hi = N3.frac (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanSeries_exact : atser q11EdgeS004G008082F03AtanRatio = q11EdgeS004G008082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082F03AtanRatio q11EdgeS004G008082F03AtanDown q11EdgeS004G008082F03AtanUp q11EdgeS004G008082F03AtanH0 q11EdgeS004G008082F03AtanP6 q11EdgeS004G008082F03AtanSeries
    q11EdgeS004G008082F03AtanDown_exact q11EdgeS004G008082F03AtanUp_exact q11EdgeS004G008082F03AtanH0_exact q11EdgeS004G008082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F03AtanDown = N3.frac (124123550911) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082F03AtanUp = N3.frac (1939430483) (17179869184) := rfl
  have hBridge6 : q11EdgeS004G008082F03AtanH0 = N3.frac (8909774621664740464102821309961695684168327348916086525523053524874089941528809796825107144851727973347060785216178860187973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b404b46b14fa306f
  have hBridge7 : q11EdgeS004G008082F03AtanP6 = N3.frac (13373660557222517710274832130724361777211392963297011599943586107526832176430746581335784372774494820075861406442710754276108329035521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ba97408bd626575e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124123550911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124123550911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G008082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (124123550911 : Int) * (8909774621664740464102821309961695684168327348916086525523053524874089941528809796825107144851727973347060785216178860187973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1105912863857739176569668308805766245713756356386899526517641835098887107722144235989456752857033308646066750445992012893423817695393403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanH0) = N3.frac (1105912863857739176569668308805766245713756356386899526517641835098887107722144235989456752857033308646066750445992012893423817695393403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124123550911 : Int) * (13373660557222517710274832130724361777211392963297011599943586107526832176430746581335784372774494820075861406442710754276108329035521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1659986237040841805766897273779943926361680774089023773739755274945519073949754707554171433980193210121991968164771871713237743129991630370909631 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanP6) = N3.frac (1659986237040841805766897273779943926361680774089023773739755274945519073949754707554171433980193210121991968164771871713237743129991630370909631) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659986237040841805766897273779943926361680774089023773739755274945519073949754707554171433980193210121991968164771871713237743129991630370909631 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1659986237040841805766897273779943926361680774089023773739755274945519073949754707554171433980193210121991968164771871713237743129991630370909631 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanP6) / (13 : Rat)) = N3.frac (1659986237040841805766897273779943926361680774089023773739755274945519073949754707554171433980193210121991968164771871713237743129991630370909631) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1105912863857739176569668308805766245713756356386899526517641835098887107722144235989456752857033308646066750445992012893423817695393403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1659986237040841805766897273779943926361680774089023773739755274945519073949754707554171433980193210121991968164771871713237743129991630370909631 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanH0) - ((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanP6) / (13 : Rat))) = N3.frac (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1105912863857739176569668308805766245713756356386899526517641835098887107722144235989456752857033308646066750445992012893423817695393403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1659986237040841805766897273779943926361680774089023773739755274945519073949754707554171433980193210121991968164771871713237743129991630370909631 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17380565999706280728636416316965365304871255942785714929695234080889871755463974622134047605079779238613984474183172771325100734072125206404527116084651500711479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanH0) + ((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanP6) / (13 : Rat))) = N3.frac (17380565999706280728636416316965365304871255942785714929695234080889871755463974622134047605079779238613984474183172771325100734072125206404527116084651500711479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1939430483 : Int) * 1099511627776 - (124123550911 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G008082F03AtanUp - q11EdgeS004G008082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17380565999706280728636416316965365304871255942785714929695234080889871755463974622134047605079779238613984474183172771325100734072125206404527116084651500711479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanH0) + ((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G008082F03AtanUp - q11EdgeS004G008082F03AtanDown)) = N3.frac (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G008082F03AtanSeries.lo = N3.frac (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f41995fff16ba518
  have hBridge52 : q11EdgeS004G008082F03AtanSeries.hi = N3.frac (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e662f43e5bb07c3b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanH0) - ((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanP6) / (13 : Rat))) = q11EdgeS004G008082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanH0) + ((q11EdgeS004G008082F03AtanDown * q11EdgeS004G008082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G008082F03AtanUp - q11EdgeS004G008082F03AtanDown)) = q11EdgeS004G008082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_de75a7cdfa8553c7 : q11EdgeS004G008082F03AtanShifted.lo = N3.frac (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ce267ecec168e24 : q11EdgeS004G008082F03AtanShifted.hi = N3.frac (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanShifted_exact : atanS q11EdgeS004G008082F03AtanReduced = q11EdgeS004G008082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082F03AtanReduced q11EdgeS004G008082F03AtanRatio q11EdgeS004G008082F03AtanIndex q11EdgeS004G008082F03AtanSeries q11EdgeS004G008082F03AtanShifted
    q11EdgeS004G008082F03AtanIndex_exact q11EdgeS004G008082F03AtanRatio_exact q11EdgeS004G008082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F03AtanSeries.lo = N3.frac (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f41995fff16ba518
  have hBridge5 : q11EdgeS004G008082F03AtanSeries.hi = N3.frac (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e662f43e5bb07c3b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G008082F03AtanSeries.lo) = N3.frac (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G008082F03AtanSeries.hi) = N3.frac (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G008082F03AtanShifted.lo = N3.frac (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de75a7cdfa8553c7
  have hBridge17 : q11EdgeS004G008082F03AtanShifted.hi = N3.frac (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ce267ecec168e24
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G008082F03AtanSeries.lo) = q11EdgeS004G008082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G008082F03AtanSeries.hi) = q11EdgeS004G008082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G008082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a1def268acae337f : q11EdgeS004G008082F03AtanPositive.lo = N3.frac (4300766607718945320059737307210882781441594701843007615863910955492979804419583849120102538198766181329697741030715577846632778223010821462001643966030275249721325529681155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c0767c196ed5f4c : q11EdgeS004G008082F03AtanPositive.hi = N3.frac (4300766607721846833518842587710875284261642604739672911365248671461681266396915608257354203776121339918481567521518874117463436396874639244405013539312714200681360715703593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082F03AtanPositive_exact : atanP q11EdgeS004G008082F03AtanMagnitude = q11EdgeS004G008082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082F03AtanMagnitude q11EdgeS004G008082F03AtanReduced q11EdgeS004G008082F03AtanShifted q11EdgeS004G008082F03AtanPositive
    q11EdgeS004G008082F03AtanReduced_exact q11EdgeS004G008082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F03AtanMagnitude = N3.frac (486054589792308601629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (1 : Int) * 54870562618750000000 < (486054589792308601629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431184027173558601628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082F03AtanShifted.lo = N3.frac (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de75a7cdfa8553c7
  have hBridge24 : q11EdgeS004G008082F03AtanShifted.hi = N3.frac (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ce267ecec168e24
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17380565999846899892085400187027949352087289119028160533031577706380322480710299492109183947438098427026479470024067175437464495400450660469000656896273341689399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4300766607718945320059737307210882781441594701843007615863910955492979804419583849120102538198766181329697741030715577846632778223010821462001643966030275249721325529681155557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082F03AtanShifted.hi) = N3.frac (4300766607718945320059737307210882781441594701843007615863910955492979804419583849120102538198766181329697741030715577846632778223010821462001643966030275249721325529681155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17380565999694777024013723283251400706763960931376028481930797146137855251408602174951575804956428830576501735237027366985718865001152468844636274086181096968649 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4300766607721846833518842587710875284261642604739672911365248671461681266396915608257354203776121339918481567521518874117463436396874639244405013539312714200681360715703593499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082F03AtanShifted.lo) = N3.frac (4300766607721846833518842587710875284261642604739672911365248671461681266396915608257354203776121339918481567521518874117463436396874639244405013539312714200681360715703593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082F03AtanPositive.lo = N3.frac (4300766607718945320059737307210882781441594701843007615863910955492979804419583849120102538198766181329697741030715577846632778223010821462001643966030275249721325529681155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1def268acae337f
  have hBridge46 : q11EdgeS004G008082F03AtanPositive.hi = N3.frac (4300766607721846833518842587710875284261642604739672911365248671461681266396915608257354203776121339918481567521518874117463436396874639244405013539312714200681360715703593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c0767c196ed5f4c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4300766607718945320059737307210882781441594701843007615863910955492979804419583849120102538198766181329697741030715577846632778223010821462001643966030275249721325529681155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4300766607718945320059737307210882781441594701843007615863910955492979804419583849120102538198766181329697741030715577846632778223010821462001643966030275249721325529681155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082F03AtanShifted.hi) = q11EdgeS004G008082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4300766607721846833518842587710875284261642604739672911365248671461681266396915608257354203776121339918481567521518874117463436396874639244405013539312714200681360715703593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4300766607721846833518842587710875284261642604739672911365248671461681266396915608257354203776121339918481567521518874117463436396874639244405013539312714200681360715703593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082F03AtanShifted.lo) = q11EdgeS004G008082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082F03AtanValue_exact : atanI q11EdgeS004G008082F03AtanArgument = q11EdgeS004G008082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082F03AtanArgument q11EdgeS004G008082F03AtanMagnitude q11EdgeS004G008082F03AtanPositive q11EdgeS004G008082F03AtanValue
    q11EdgeS004G008082F03AtanMagnitude_exact q11EdgeS004G008082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F03AtanArgument = N3.frac (486054589792308601629) (54870562618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54870562618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54870562618749999999 rfl
  have hInt7 : (0 : Int) * 54870562618750000000 ≤ (486054589792308601629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486054589792308601629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082F03AtanPositive.lo = N3.frac (4300766607718945320059737307210882781441594701843007615863910955492979804419583849120102538198766181329697741030715577846632778223010821462001643966030275249721325529681155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1def268acae337f
  have hBridge10 : q11EdgeS004G008082F03AtanPositive.hi = N3.frac (4300766607721846833518842587710875284261642604739672911365248671461681266396915608257354203776121339918481567521518874117463436396874639244405013539312714200681360715703593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c0767c196ed5f4c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1603508560229 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4300766607718945320059737307210882781441594701843007615863910955492979804419583849120102538198766181329697741030715577846632778223010821462001643966030275249721325529681155557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1855833123049044078500344190432919636411876926264459140206919785423209146066481404378432053151590296833107633004152366132283374202130619460548367355151529920112748749737951232 rfl
  have hInt13 : (4300766607718945320059737307210882781441594701843007615863910955492979804419583849120102538198766181329697741030715577846632778223010821462001643966030275249721325529681155557 : Int) * 1099511627776 < ((1603508560229 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1093164475604590132194538407439064439820095893015737928638577408094597791114489902115905973024816758344126180726366501839920452220057531141195303150117308479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G008082F03AtanPositive.lo) = N3.frac (1603508560229) 1099511627776 := root129_rdn_cert (1603508560229 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1603508560231 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4300766607721846833518842587710875284261642604739672911365248671461681266396915608257354203776121339918481567521518874117463436396874639244405013539312714200681360715703593499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2097083310830229238909289524028075680387548685908144141610315719592416311066650315809051291799515322740955995841041014550525457060125917805889667215296816825878453218101428223 rfl
  have hInt17 : (4300766607721846833518842587710875284261642604739672911365248671461681266396915608257354203776121339918481567521518874117463436396874639244405013539312714200681360715703593499 : Int) * 1099511627776 ≤ (1603508560231 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 851914287823404971785593073843908395844424133372052927235181473925390626114320990685286734376891732436277817889477853421678369362062232795854003289972021574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G008082F03AtanPositive.hi) = N3.frac (1603508560231) 1099511627776 := root129_rup_cert (1603508560231 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082F03AtanValue.lo = N3.frac (1603508560229) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G008082F03AtanValue.hi = N3.frac (1603508560231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603508560229 : Int) * 1099511627776 = (1603508560229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082F03AtanPositive.lo) = q11EdgeS004G008082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603508560231 : Int) * 1099511627776 = (1603508560231 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082F03AtanPositive.hi) = q11EdgeS004G008082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082F03 : EV := ⟨⟨((5683990412941 : Rat) / 1099511627776), ((5683990412949 : Rat) / 1099511627776)⟩, ⟨((3836069736481 : Rat) / 2199023255552), ((3836069736483 : Rat) / 2199023255552)⟩, ⟨((1603508560229 : Rat) / 1099511627776), ((1603508560231 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G008082F03AtU_exact : edge q11EdgeS004G008082F03U q11EdgeS004G008082Y = q11EdgeS004G008082F03 := by
  refine q11Edge082_exact q11EdgeS004G008082F03U q11EdgeS004G008082Y q11EdgeS004G008082F03LogArgument q11EdgeS004G008082F03AtanArgument q11EdgeS004G008082F03LogValue q11EdgeS004G008082F03AtanValue q11EdgeS004G008082F03
    q11EdgeS004G008082F03LogArgument_exact q11EdgeS004G008082F03AtanArgument_exact q11EdgeS004G008082F03LogValue_exact q11EdgeS004G008082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082F03U = N3.frac (486054589792308601629) (85473823748375605000) := rfl
  have hBridge5 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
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
  have hInt17 : 0 < (85473823748375605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85473823748375604999 rfl
  have hInt18 : (0 : Int) * 85473823748375605000 ≤ (486054589792308601629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486054589792308601629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082F03LogValue.lo = N3.frac (3836069736481) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G008082F03LogValue.hi = N3.frac (3836069736483) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3836069736481 : Int) * (2199023255552 : Int) = (3836069736481 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.lo) = N3.frac (3836069736481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3836069736483 : Int) * (2199023255552 : Int) = (3836069736483 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.hi) = N3.frac (3836069736483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082F03AtanValue.lo = N3.frac (1603508560229) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G008082F03AtanValue.hi = N3.frac (1603508560231) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3836069736481 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1637046480929 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.lo) - (1 : Rat)) = N3.frac (1637046480929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (486054589792308601629 : Int) * (1637046480929 : Int) * (187958926163630774578797608960000 : Int) = (795693955758887441287531406833341 : Int) * 85473823748375605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.lo) - (1 : Rat))) = N3.frac (795693955758887441287531406833341) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (1603508560229 : Int) * (1174743288522692341117485056 : Int) = (1099817710796837504246171875 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082F03AtanValue.lo) = N3.frac (1099817710796837504246171875) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((795693955758887441287531406833341 : Int) * 1174743288522692341117485056 + (1099817710796837504246171875 : Int) * 187958926163630774578797608960000) * (187958926163630774578797608960000 : Int) = (971664789486381441966918906833341 : Int) * 187958926163630774578797608960000 * 1174743288522692341117485056 := rfl
  have hBridge57 : ((q11EdgeS004G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F03AtanValue.lo)) = N3.frac (971664789486381441966918906833341) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3836069736483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1637046480931 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.hi) - (1 : Rat)) = N3.frac (1637046480931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (486054589792308601629 : Int) * (1637046480931 : Int) * (187958926163630774578797608960000 : Int) = (795693955759859550467116024036599 : Int) * 85473823748375605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.hi) - (1 : Rat))) = N3.frac (795693955759859550467116024036599) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (1603508560231 : Int) * (1174743288522692341117485056 : Int) = (1099817710798209268311640625 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082F03AtanValue.hi) = N3.frac (1099817710798209268311640625) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (187958926163630774578797608960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((795693955759859550467116024036599 : Int) * 1174743288522692341117485056 + (1099817710798209268311640625 : Int) * 187958926163630774578797608960000) * (187958926163630774578797608960000 : Int) = (971664789487573033396978524036599 : Int) * 187958926163630774578797608960000 * 1174743288522692341117485056 := rfl
  have hBridge77 : ((q11EdgeS004G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F03AtanValue.hi)) = N3.frac (971664789487573033396978524036599) (187958926163630774578797608960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (187958926163630774578797608960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5683990412941 : Int) * 187958926163630774578797608960000 ≤ (971664789486381441966918906833341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33014907089579699903410907119616 rfl
  have hInt80 : (971664789486381441966918906833341 : Int) * 1099511627776 < ((5683990412941 : Int)+1) * 187958926163630774578797608960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154944019074051074675386701840383 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F03AtanValue.lo))) = N3.frac (5683990412941) 1099511627776 := root129_rdn_cert (5683990412941 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (187958926163630774578797608960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5683990412949 : Int)-1) * 187958926163630774578797608960000 < (971664789487573033396978524036599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27471056852945645729483874893823 rfl
  have hInt84 : (971664789487573033396978524036599 : Int) * 1099511627776 ≤ (5683990412949 : Int) * 187958926163630774578797608960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160487869310685128849313734066176 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F03AtanValue.hi))) = N3.frac (5683990412949) 1099511627776 := root129_rup_cert (5683990412949 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082F03.g.lo = N3.frac (5683990412941) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5683990412941 : Int) * 1099511627776 = (5683990412941 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F03AtanValue.lo))) = q11EdgeS004G008082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082F03.g.hi = N3.frac (5683990412949) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5683990412949 : Int) * 1099511627776 = (5683990412949 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082F03AtanValue.hi))) = q11EdgeS004G008082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082F03.l.lo = N3.frac (3836069736481) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3836069736481 : Int) * 2199023255552 = (3836069736481 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.lo) = q11EdgeS004G008082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082F03.l.hi = N3.frac (3836069736483) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3836069736483 : Int) * 2199023255552 = (3836069736483 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082F03LogValue.hi) = q11EdgeS004G008082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082F03.a.lo = N3.frac (1603508560229) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1603508560229 : Int) * 1099511627776 = (1603508560229 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G008082F03AtanValue.lo = q11EdgeS004G008082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082F03.a.hi = N3.frac (1603508560231) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1603508560231 : Int) * 1099511627776 = (1603508560231 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G008082F03AtanValue.hi = q11EdgeS004G008082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082F03_exact : edge (q11EdgeS004G008082X + frequencyEdge 3) q11EdgeS004G008082Y = q11EdgeS004G008082F03 := by
  rw [q11EdgeS004G008082F03U_exact]
  exact q11EdgeS004G008082F03AtU_exact

end Li2Lean.P0.Q11Data
end
