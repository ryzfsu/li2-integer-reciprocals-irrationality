/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G017.Coordinates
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
def q11EdgeS002G017082F04U : Rat := ((2165880089659208459989 : Rat) / 314254124249208805000)
def q11EdgeS002G017082F04LogArgument : Rat := ((4693911188711954594384518561763069013880121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082F04AtanArgument : Rat := ((2165880089659208459989 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082F04U_exact : q11EdgeS002G017082X + frequencyEdge 4 = q11EdgeS002G017082F04U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 2 + (9 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (2165880089659208459989 : Int) * 314254124249208805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G017082X + frequencyEdge 4) = N3.frac (2165880089659208459989) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082F04U = N3.frac (2165880089659208459989) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2165880089659208459989 : Int) * 314254124249208805000 = (2165880089659208459989 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X + frequencyEdge 4) = q11EdgeS002G017082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082F04LogArgument_exact : q11EdgeS002G017082F04U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082F04LogArgument := by
  have hBridge1 : q11EdgeS002G017082F04U = N3.frac (2165880089659208459989) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2165880089659208459989 : Int) * (2165880089659208459989 : Int) * (98755654607637165478828668489528025000000 : Int) = (4691036562782180877415612311763069013880121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082F04U * q11EdgeS002G017082F04U) = N3.frac (4691036562782180877415612311763069013880121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04U ^ 2) = (q11EdgeS002G017082F04U * q11EdgeS002G017082F04U) := pow_two q11EdgeS002G017082F04U
  have hBridge8 : (q11EdgeS002G017082F04U ^ 2) = N3.frac (4691036562782180877415612311763069013880121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt10 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10723107627500000 : Int) * (10723107627500000 : Int) * (3950226184305486619153146739581121 : Int) = (114985037190948678756250000000000 : Int) * 62850824849841761 * 62850824849841761 := rfl
  have hBridge14 : (q11EdgeS002G017082Y * q11EdgeS002G017082Y) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G017082Y ^ 2) = (q11EdgeS002G017082Y * q11EdgeS002G017082Y) := pow_two q11EdgeS002G017082Y
  have hBridge16 : (q11EdgeS002G017082Y ^ 2) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := hBridge15.trans hBridge14
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4691036562782180877415612311763069013880121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (4693911188711954594384518561763069013880121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082F04U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (4693911188711954594384518561763069013880121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082F04LogArgument = N3.frac (4693911188711954594384518561763069013880121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4693911188711954594384518561763069013880121 : Int) * 98755654607637165478828668489528025000000 = (4693911188711954594384518561763069013880121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082F04U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082F04AtanArgument_exact : q11EdgeS002G017082F04U / q11EdgeS002G017082Y = q11EdgeS002G017082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G017082F04U = N3.frac (2165880089659208459989) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2165880089659208459989 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (2165880089659208459989 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082F04U / q11EdgeS002G017082Y) = N3.frac (2165880089659208459989) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082F04AtanArgument = N3.frac (2165880089659208459989) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2165880089659208459989 : Int) * 53615538137500000000 = (2165880089659208459989 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082F04U / q11EdgeS002G017082Y) = q11EdgeS002G017082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082F04LogK : Int := 6
def q11EdgeS002G017082F04LogDown : Rat := ((816568737291 : Rat) / 1099511627776)
def q11EdgeS002G017082F04LogUp : Rat := ((204142184323 : Rat) / 274877906944)
def q11EdgeS002G017082F04LogY : Rat := ((-282942890485 : Rat) / 1916080365067)
theorem q11EdgeS002G017082F04LogK_exact : logRed q11EdgeS002G017082F04LogArgument = q11EdgeS002G017082F04LogK := by
  have hBridge1 : q11EdgeS002G017082F04LogArgument = N3.frac (4693911188711954594384518561763069013880121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8453870641726834705227910043472087766281 : Int) * 4693911188711954594384518561763069013880121 + (-401817173414355119476927265961368381233424 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082F04LogArgument.num = (4693911188711954594384518561763069013880121 : Int) ∧ q11EdgeS002G017082F04LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (8453870641726834705227910043472087766281) (-401817173414355119476927265961368381233424) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4693911188711954594384518561763069013880121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4693911188711954594384518561763069013880121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4693911188711954594384518561763069013880121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98755654607637165478828668489528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98755654607637165478828668489528025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98755654607637165478828668489528025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3160180947444389295322517391664896800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4693911188711954594384518561763069013880121 : Int) * 1 * (3160180947444389295322517391664896800000000 : Int) = (4693911188711954594384518561763069013880121 : Int) * 98755654607637165478828668489528025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082F04LogArgument / pow2z (5 : Int)) = N3.frac (4693911188711954594384518561763069013880121) (3160180947444389295322517391664896800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3160180947444389295322517391664896800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3160180947444389295322517391664896799999999 rfl
  have hInt41 : (4 : Int) * 3160180947444389295322517391664896800000000 < (4693911188711954594384518561763069013880121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1441009776358306601863486118629619841640362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G017082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G017082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4693911188711954594384518561763069013880121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G017082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G017082F04LogDown_exact : rdn (q11EdgeS002G017082F04LogArgument / pow2z q11EdgeS002G017082F04LogK) = q11EdgeS002G017082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G017082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F04LogArgument = N3.frac (4693911188711954594384518561763069013880121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6320361894888778590645034783329793600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4693911188711954594384518561763069013880121 : Int) * 1 * (6320361894888778590645034783329793600000000 : Int) = (4693911188711954594384518561763069013880121 : Int) * 98755654607637165478828668489528025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F04LogArgument / pow2z q11EdgeS002G017082F04LogK) = N3.frac (4693911188711954594384518561763069013880121) (6320361894888778590645034783329793600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6320361894888778590645034783329793600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816568737291 : Int) * 6320361894888778590645034783329793600000000 ≤ (4693911188711954594384518561763069013880121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5178312214033194475815067521105840837840896 rfl
  have hInt18 : (4693911188711954594384518561763069013880121 : Int) * 1099511627776 < ((816568737291 : Int)+1) * 6320361894888778590645034783329793600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1142049680855584114829967262223952762159103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082F04LogArgument / pow2z q11EdgeS002G017082F04LogK)) = N3.frac (816568737291) 1099511627776 := root129_rdn_cert (816568737291 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082F04LogDown = N3.frac (816568737291) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816568737291 : Int) * 1099511627776 = (816568737291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082F04LogArgument / pow2z q11EdgeS002G017082F04LogK)) = q11EdgeS002G017082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082F04LogUp_exact : rup (q11EdgeS002G017082F04LogArgument / pow2z q11EdgeS002G017082F04LogK) = q11EdgeS002G017082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G017082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G017082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F04LogArgument = N3.frac (4693911188711954594384518561763069013880121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6320361894888778590645034783329793600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4693911188711954594384518561763069013880121 : Int) * 1 * (6320361894888778590645034783329793600000000 : Int) = (4693911188711954594384518561763069013880121 : Int) * 98755654607637165478828668489528025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F04LogArgument / pow2z q11EdgeS002G017082F04LogK) = N3.frac (4693911188711954594384518561763069013880121) (6320361894888778590645034783329793600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6320361894888778590645034783329793600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816568737292 : Int)-1) * 6320361894888778590645034783329793600000000 < (4693911188711954594384518561763069013880121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5178312214033194475815067521105840837840895 rfl
  have hInt18 : (4693911188711954594384518561763069013880121 : Int) * 1099511627776 ≤ (816568737292 : Int) * 6320361894888778590645034783329793600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1142049680855584114829967262223952762159104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082F04LogArgument / pow2z q11EdgeS002G017082F04LogK)) = N3.frac (816568737292) 1099511627776 := root129_rup_cert (816568737292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082F04LogUp = N3.frac (204142184323) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816568737292 : Int) * 274877906944 = (204142184323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082F04LogArgument / pow2z q11EdgeS002G017082F04LogK)) = q11EdgeS002G017082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082F04LogY_exact : logCoordinate q11EdgeS002G017082F04LogDown = q11EdgeS002G017082F04LogY := by
  have hBridge1 : q11EdgeS002G017082F04LogDown = N3.frac (816568737291) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816568737291 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282942890485 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082F04LogDown - (1 : Rat)) = N3.frac (-282942890485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816568737291 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916080365067 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082F04LogDown + (1 : Rat)) = N3.frac (1916080365067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282942890485 : Int) * 1099511627776 * (1916080365067 : Int) = (-282942890485 : Int) * 1099511627776 * (1916080365067 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082F04LogDown - (1 : Rat)) / (q11EdgeS002G017082F04LogDown + (1 : Rat))) = N3.frac (-282942890485) (1916080365067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082F04LogDown = ((q11EdgeS002G017082F04LogDown - (1 : Rat)) / (q11EdgeS002G017082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082F04LogDown = N3.frac (-282942890485) (1916080365067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt23 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282942890485 : Int) * 1916080365067 = (-282942890485 : Int) * 1916080365067 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082F04LogDown = q11EdgeS002G017082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082F04LogH0 : Rat := ((465647602937221869029629465530510431944224207871138971034022460725311997609659017351378866132891922192212965388278027900079132 : Rat) / 462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157)
def q11EdgeS002G017082F04LogH1 : Rat := ((42526124842492744706839597025097262056790842123046116179116500342294294695291015698408465434797252711 : Rat) / 125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213)
def q11EdgeS002G017082F04LogH2 : Rat := ((34837159624195210812746087868394691237647034496675985456480568814224145296992 : Rat) / 171468979002425820027033390011131480702065831487850008486892113239555772665585)
def q11EdgeS002G017082F04LogH3 : Rat := ((1357447819779592200039156434091186144582278366297279 : Rat) / 9340886962917288298996827820006722787239328782866853)
def q11EdgeS002G017082F04LogH4 : Rat := ((41105513732832228264876404 : Rat) / 363465032574133511397534411)
def q11EdgeS002G017082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082F04LogP1 : Rat := ((80056679276006703535225 : Rat) / 3671363965395287993914489)
def q11EdgeS002G017082F04LogP2 : Rat := ((6409071896701401209715046431931584512815800625 : Rat) / 13478913366403013418465841010110711092697444131121)
def q11EdgeS002G017082F04LogP3 : Rat := ((513089013291092042425174982956911208942952226242357072683426264515625 : Rat) / 49485996826096917756719593076805622136238335205728718178035241916177712169)
def q11EdgeS002G017082F04LogP4 : Rat := ((41076202577087696378502176167445321136880389785820917229351384949145891348925370659750390625 : Rat) / 181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641)
def q11EdgeS002G017082F04LogP5 : Rat := ((3288424375590189730870300161855808340792734685465834017741867339104374960266970540483379088469456005733262197265625 : Rat) / 667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449)
def q11EdgeS002G017082F04LogP6 : Rat := ((263260335560026426564908893878566659623610991917882365515599266837890415165203067093116011306746636793426372321380205529781031015869140625 : Rat) / 2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561)
theorem q11EdgeS002G017082F04LogH6_exact : hsum (q11EdgeS002G017082F04LogY ^ 2) 6 0 = q11EdgeS002G017082F04LogH6 := by
  have hBridge1 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt2 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge6 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge8 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082F04LogH5_exact : hsum (q11EdgeS002G017082F04LogY ^ 2) 5 1 = q11EdgeS002G017082F04LogH5 := by
  have hBridge1 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt2 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge6 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge8 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80056679276006703535225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3671363965395287993914489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH6)) = q11EdgeS002G017082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 5 0 q11EdgeS002G017082F04LogH6 q11EdgeS002G017082F04LogH5 q11EdgeS002G017082F04LogH6_exact hBridge32
theorem q11EdgeS002G017082F04LogH4_exact : hsum (q11EdgeS002G017082F04LogY ^ 2) 4 2 = q11EdgeS002G017082F04LogH4 := by
  have hBridge1 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt2 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge6 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge8 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F04LogH4 = N3.frac (41105513732832228264876404) (363465032574133511397534411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40385003619348167933059379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80056679276006703535225 : Int) * (1 : Int) * (40385003619348167933059379 : Int) = (80056679276006703535225 : Int) * 3671363965395287993914489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH5) = N3.frac (80056679276006703535225) (40385003619348167933059379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40385003619348167933059379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363465032574133511397534411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40385003619348167933059379 + (80056679276006703535225 : Int) * 9) * (363465032574133511397534411 : Int) = (41105513732832228264876404 : Int) * 9 * 40385003619348167933059379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH5)) = N3.frac (41105513732832228264876404) (363465032574133511397534411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363465032574133511397534411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363465032574133511397534411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41105513732832228264876404 : Int) * 363465032574133511397534411 = (41105513732832228264876404 : Int) * 363465032574133511397534411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH5)) = q11EdgeS002G017082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 4 1 q11EdgeS002G017082F04LogH5 q11EdgeS002G017082F04LogH4 q11EdgeS002G017082F04LogH5_exact hBridge32
theorem q11EdgeS002G017082F04LogH3_exact : hsum (q11EdgeS002G017082F04LogY ^ 2) 3 3 = q11EdgeS002G017082F04LogH3 := by
  have hBridge1 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt2 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge6 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge8 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F04LogH3 = N3.frac (1357447819779592200039156434091186144582278366297279) (9340886962917288298996827820006722787239328782866853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F04LogH4 = N3.frac (41105513732832228264876404) (363465032574133511397534411) := rfl
  have hInt19 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363465032574133511397534411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1334412423273898328428118260000960398177046968980979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80056679276006703535225 : Int) * (41105513732832228264876404 : Int) * (1334412423273898328428118260000960398177046968980979 : Int) = (3290770929384838801576882012889392343604485330900 : Int) * 3671363965395287993914489 * 363465032574133511397534411 := rfl
  have hBridge23 : ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH4) = N3.frac (3290770929384838801576882012889392343604485330900) (1334412423273898328428118260000960398177046968980979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1334412423273898328428118260000960398177046968980979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9340886962917288298996827820006722787239328782866853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1334412423273898328428118260000960398177046968980979 + (3290770929384838801576882012889392343604485330900 : Int) * 7) * (9340886962917288298996827820006722787239328782866853 : Int) = (1357447819779592200039156434091186144582278366297279 : Int) * 7 * 1334412423273898328428118260000960398177046968980979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH4)) = N3.frac (1357447819779592200039156434091186144582278366297279) (9340886962917288298996827820006722787239328782866853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9340886962917288298996827820006722787239328782866853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9340886962917288298996827820006722787239328782866853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1357447819779592200039156434091186144582278366297279 : Int) * 9340886962917288298996827820006722787239328782866853 = (1357447819779592200039156434091186144582278366297279 : Int) * 9340886962917288298996827820006722787239328782866853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH4)) = q11EdgeS002G017082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 3 2 q11EdgeS002G017082F04LogH4 q11EdgeS002G017082F04LogH3 q11EdgeS002G017082F04LogH4_exact hBridge32
theorem q11EdgeS002G017082F04LogH2_exact : hsum (q11EdgeS002G017082F04LogY ^ 2) 2 4 = q11EdgeS002G017082F04LogH2 := by
  have hBridge1 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt2 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge6 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge8 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F04LogH2 = N3.frac (34837159624195210812746087868394691237647034496675985456480568814224145296992) (171468979002425820027033390011131480702065831487850008486892113239555772665585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F04LogH3 = N3.frac (1357447819779592200039156434091186144582278366297279) (9340886962917288298996827820006722787239328782866853) := rfl
  have hInt19 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9340886962917288298996827820006722787239328782866853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34293795800485164005406678002226296140413166297570001697378422647911154533117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80056679276006703535225 : Int) * (1357447819779592200039156434091186144582278366297279 : Int) * (34293795800485164005406678002226296140413166297570001697378422647911154533117 : Int) = (108672764742009361467881973233679019446773639821196751820429233262598152775 : Int) * 3671363965395287993914489 * 9340886962917288298996827820006722787239328782866853 := rfl
  have hBridge23 : ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH3) = N3.frac (108672764742009361467881973233679019446773639821196751820429233262598152775) (34293795800485164005406678002226296140413166297570001697378422647911154533117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34293795800485164005406678002226296140413166297570001697378422647911154533117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (171468979002425820027033390011131480702065831487850008486892113239555772665585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34293795800485164005406678002226296140413166297570001697378422647911154533117 + (108672764742009361467881973233679019446773639821196751820429233262598152775 : Int) * 5) * (171468979002425820027033390011131480702065831487850008486892113239555772665585 : Int) = (34837159624195210812746087868394691237647034496675985456480568814224145296992 : Int) * 5 * 34293795800485164005406678002226296140413166297570001697378422647911154533117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH3)) = N3.frac (34837159624195210812746087868394691237647034496675985456480568814224145296992) (171468979002425820027033390011131480702065831487850008486892113239555772665585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (171468979002425820027033390011131480702065831487850008486892113239555772665585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171468979002425820027033390011131480702065831487850008486892113239555772665585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34837159624195210812746087868394691237647034496675985456480568814224145296992 : Int) * 171468979002425820027033390011131480702065831487850008486892113239555772665585 = (34837159624195210812746087868394691237647034496675985456480568814224145296992 : Int) * 171468979002425820027033390011131480702065831487850008486892113239555772665585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH3)) = q11EdgeS002G017082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 2 3 q11EdgeS002G017082F04LogH3 q11EdgeS002G017082F04LogH2 q11EdgeS002G017082F04LogH3_exact hBridge32
theorem q11EdgeS002G017082F04LogH1_exact : hsum (q11EdgeS002G017082F04LogY ^ 2) 1 5 = q11EdgeS002G017082F04LogH1 := by
  have hBridge1 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt2 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge6 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge8 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F04LogH1 = N3.frac (42526124842492744706839597025097262056790842123046116179116500342294294695291015698408465434797252711) (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F04LogH2 = N3.frac (34837159624195210812746087868394691237647034496675985456480568814224145296992) (171468979002425820027033390011131480702065831487850008486892113239555772665585) := rfl
  have hInt19 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171468979002425820027033390011131480702065831487850008486892113239555772665585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80056679276006703535225 : Int) * (34837159624195210812746087868394691237647034496675985456480568814224145296992 : Int) * (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 : Int) = (557789462984249242755580117932349567534472573313962404304514122180061826402817299915367180791708640 : Int) * 3671363965395287993914489 * 171468979002425820027033390011131480702065831487850008486892113239555772665585 := rfl
  have hBridge23 : ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH2) = N3.frac (557789462984249242755580117932349567534472573313962404304514122180061826402817299915367180791708640) (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 + (557789462984249242755580117932349567534472573313962404304514122180061826402817299915367180791708640 : Int) * 3) * (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 : Int) = (42526124842492744706839597025097262056790842123046116179116500342294294695291015698408465434797252711 : Int) * 3 * 125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH2)) = N3.frac (42526124842492744706839597025097262056790842123046116179116500342294294695291015698408465434797252711) (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42526124842492744706839597025097262056790842123046116179116500342294294695291015698408465434797252711 : Int) * 125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 = (42526124842492744706839597025097262056790842123046116179116500342294294695291015698408465434797252711 : Int) * 125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH2)) = q11EdgeS002G017082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 1 4 q11EdgeS002G017082F04LogH2 q11EdgeS002G017082F04LogH1 q11EdgeS002G017082F04LogH2_exact hBridge32
theorem q11EdgeS002G017082F04LogH0_exact : hsum (q11EdgeS002G017082F04LogY ^ 2) 0 6 = q11EdgeS002G017082F04LogH0 := by
  have hBridge1 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt2 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge6 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge8 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F04LogH0 = N3.frac (465647602937221869029629465530510431944224207871138971034022460725311997609659017351378866132891922192212965388278027900079132) (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F04LogH1 = N3.frac (42526124842492744706839597025097262056790842123046116179116500342294294695291015698408465434797252711) (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213) := rfl
  have hInt19 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80056679276006703535225 : Int) * (42526124842492744706839597025097262056790842123046116179116500342294294695291015698408465434797252711 : Int) * (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 : Int) = (3404500337366862754728268660306244462723311090363902604469593490366704718294964285613574074922255859494928875560281415244975 : Int) * 3671363965395287993914489 * 125905006138525486392252050721494737467769108649196461324435958660342698606664595195479294762016632213 := rfl
  have hBridge23 : ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH1) = N3.frac (3404500337366862754728268660306244462723311090363902604469593490366704718294964285613574074922255859494928875560281415244975) (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 + (3404500337366862754728268660306244462723311090363902604469593490366704718294964285613574074922255859494928875560281415244975 : Int) * 1) * (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 : Int) = (465647602937221869029629465530510431944224207871138971034022460725311997609659017351378866132891922192212965388278027900079132 : Int) * 1 * 462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH1)) = N3.frac (465647602937221869029629465530510431944224207871138971034022460725311997609659017351378866132891922192212965388278027900079132) (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (465647602937221869029629465530510431944224207871138971034022460725311997609659017351378866132891922192212965388278027900079132 : Int) * 462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 = (465647602937221869029629465530510431944224207871138971034022460725311997609659017351378866132891922192212965388278027900079132 : Int) * 462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082F04LogY ^ 2) * q11EdgeS002G017082F04LogH1)) = q11EdgeS002G017082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 0 5 q11EdgeS002G017082F04LogH1 q11EdgeS002G017082F04LogH0 q11EdgeS002G017082F04LogH1_exact hBridge32
theorem q11EdgeS002G017082F04LogP0_exact : (q11EdgeS002G017082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082F04LogP0 := by
  have hBridge1 : q11EdgeS002G017082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082F04LogP1_exact : (q11EdgeS002G017082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082F04LogP1 := by
  have hBridge1 : q11EdgeS002G017082F04LogP1 = N3.frac (80056679276006703535225) (3671363965395287993914489) := rfl
  have hBridge2 : q11EdgeS002G017082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt4 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge8 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge10 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80056679276006703535225 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1 * 3671363965395287993914489 := rfl
  have hBridge15 : (q11EdgeS002G017082F04LogP0 * (q11EdgeS002G017082F04LogY ^ 2)) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80056679276006703535225 : Int) * 3671363965395287993914489 = (80056679276006703535225 : Int) * 3671363965395287993914489 := rfl
  have hBridge19 : (q11EdgeS002G017082F04LogP0 * (q11EdgeS002G017082F04LogY ^ 2)) = q11EdgeS002G017082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 0 q11EdgeS002G017082F04LogP0 q11EdgeS002G017082F04LogP1 q11EdgeS002G017082F04LogP0_exact hBridge19
theorem q11EdgeS002G017082F04LogP2_exact : (q11EdgeS002G017082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082F04LogP2 := by
  have hBridge1 : q11EdgeS002G017082F04LogP2 = N3.frac (6409071896701401209715046431931584512815800625) (13478913366403013418465841010110711092697444131121) := rfl
  have hBridge2 : q11EdgeS002G017082F04LogP1 = N3.frac (80056679276006703535225) (3671363965395287993914489) := rfl
  have hBridge3 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt4 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge8 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge10 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge9.trans hBridge8
  have hInt11 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13478913366403013418465841010110711092697444131121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80056679276006703535225 : Int) * (80056679276006703535225 : Int) * (13478913366403013418465841010110711092697444131121 : Int) = (6409071896701401209715046431931584512815800625 : Int) * 3671363965395287993914489 * 3671363965395287993914489 := rfl
  have hBridge15 : (q11EdgeS002G017082F04LogP1 * (q11EdgeS002G017082F04LogY ^ 2)) = N3.frac (6409071896701401209715046431931584512815800625) (13478913366403013418465841010110711092697444131121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13478913366403013418465841010110711092697444131121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13478913366403013418465841010110711092697444131121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6409071896701401209715046431931584512815800625 : Int) * 13478913366403013418465841010110711092697444131121 = (6409071896701401209715046431931584512815800625 : Int) * 13478913366403013418465841010110711092697444131121 := rfl
  have hBridge19 : (q11EdgeS002G017082F04LogP1 * (q11EdgeS002G017082F04LogY ^ 2)) = q11EdgeS002G017082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 1 q11EdgeS002G017082F04LogP1 q11EdgeS002G017082F04LogP2 q11EdgeS002G017082F04LogP1_exact hBridge19
theorem q11EdgeS002G017082F04LogP3_exact : (q11EdgeS002G017082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082F04LogP3 := by
  have hBridge1 : q11EdgeS002G017082F04LogP3 = N3.frac (513089013291092042425174982956911208942952226242357072683426264515625) (49485996826096917756719593076805622136238335205728718178035241916177712169) := rfl
  have hBridge2 : q11EdgeS002G017082F04LogP2 = N3.frac (6409071896701401209715046431931584512815800625) (13478913366403013418465841010110711092697444131121) := rfl
  have hBridge3 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt4 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge8 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge10 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge9.trans hBridge8
  have hInt11 : (13478913366403013418465841010110711092697444131121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49485996826096917756719593076805622136238335205728718178035241916177712169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6409071896701401209715046431931584512815800625 : Int) * (80056679276006703535225 : Int) * (49485996826096917756719593076805622136238335205728718178035241916177712169 : Int) = (513089013291092042425174982956911208942952226242357072683426264515625 : Int) * 13478913366403013418465841010110711092697444131121 * 3671363965395287993914489 := rfl
  have hBridge15 : (q11EdgeS002G017082F04LogP2 * (q11EdgeS002G017082F04LogY ^ 2)) = N3.frac (513089013291092042425174982956911208942952226242357072683426264515625) (49485996826096917756719593076805622136238335205728718178035241916177712169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49485996826096917756719593076805622136238335205728718178035241916177712169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49485996826096917756719593076805622136238335205728718178035241916177712169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (513089013291092042425174982956911208942952226242357072683426264515625 : Int) * 49485996826096917756719593076805622136238335205728718178035241916177712169 = (513089013291092042425174982956911208942952226242357072683426264515625 : Int) * 49485996826096917756719593076805622136238335205728718178035241916177712169 := rfl
  have hBridge19 : (q11EdgeS002G017082F04LogP2 * (q11EdgeS002G017082F04LogY ^ 2)) = q11EdgeS002G017082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 2 q11EdgeS002G017082F04LogP2 q11EdgeS002G017082F04LogP3 q11EdgeS002G017082F04LogP2_exact hBridge19
theorem q11EdgeS002G017082F04LogP4_exact : (q11EdgeS002G017082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082F04LogP4 := by
  have hBridge1 : q11EdgeS002G017082F04LogP4 = N3.frac (41076202577087696378502176167445321136880389785820917229351384949145891348925370659750390625) (181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641) := rfl
  have hBridge2 : q11EdgeS002G017082F04LogP3 = N3.frac (513089013291092042425174982956911208942952226242357072683426264515625) (49485996826096917756719593076805622136238335205728718178035241916177712169) := rfl
  have hBridge3 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt4 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge8 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge10 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge9.trans hBridge8
  have hInt11 : (49485996826096917756719593076805622136238335205728718178035241916177712169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (513089013291092042425174982956911208942952226242357072683426264515625 : Int) * (80056679276006703535225 : Int) * (181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641 : Int) = (41076202577087696378502176167445321136880389785820917229351384949145891348925370659750390625 : Int) * 49485996826096917756719593076805622136238335205728718178035241916177712169 * 3671363965395287993914489 := rfl
  have hBridge15 : (q11EdgeS002G017082F04LogP3 * (q11EdgeS002G017082F04LogY ^ 2)) = N3.frac (41076202577087696378502176167445321136880389785820917229351384949145891348925370659750390625) (181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41076202577087696378502176167445321136880389785820917229351384949145891348925370659750390625 : Int) * 181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641 = (41076202577087696378502176167445321136880389785820917229351384949145891348925370659750390625 : Int) * 181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641 := rfl
  have hBridge19 : (q11EdgeS002G017082F04LogP3 * (q11EdgeS002G017082F04LogY ^ 2)) = q11EdgeS002G017082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 3 q11EdgeS002G017082F04LogP3 q11EdgeS002G017082F04LogP4 q11EdgeS002G017082F04LogP3_exact hBridge19
theorem q11EdgeS002G017082F04LogP5_exact : (q11EdgeS002G017082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082F04LogP5 := by
  have hBridge1 : q11EdgeS002G017082F04LogP5 = N3.frac (3288424375590189730870300161855808340792734685465834017741867339104374960266970540483379088469456005733262197265625) (667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449) := rfl
  have hBridge2 : q11EdgeS002G017082F04LogP4 = N3.frac (41076202577087696378502176167445321136880389785820917229351384949145891348925370659750390625) (181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641) := rfl
  have hBridge3 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt4 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge8 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge10 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge9.trans hBridge8
  have hInt11 : (181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41076202577087696378502176167445321136880389785820917229351384949145891348925370659750390625 : Int) * (80056679276006703535225 : Int) * (667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449 : Int) = (3288424375590189730870300161855808340792734685465834017741867339104374960266970540483379088469456005733262197265625 : Int) * 181681105538997815861835571026687932853923677704468198159359247706122220211637222504299126640716641 * 3671363965395287993914489 := rfl
  have hBridge15 : (q11EdgeS002G017082F04LogP4 * (q11EdgeS002G017082F04LogY ^ 2)) = N3.frac (3288424375590189730870300161855808340792734685465834017741867339104374960266970540483379088469456005733262197265625) (667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3288424375590189730870300161855808340792734685465834017741867339104374960266970540483379088469456005733262197265625 : Int) * 667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449 = (3288424375590189730870300161855808340792734685465834017741867339104374960266970540483379088469456005733262197265625 : Int) * 667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449 := rfl
  have hBridge19 : (q11EdgeS002G017082F04LogP4 * (q11EdgeS002G017082F04LogY ^ 2)) = q11EdgeS002G017082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 4 q11EdgeS002G017082F04LogP4 q11EdgeS002G017082F04LogP5 q11EdgeS002G017082F04LogP4_exact hBridge19
theorem q11EdgeS002G017082F04LogP6_exact : (q11EdgeS002G017082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082F04LogP6 := by
  have hBridge1 : q11EdgeS002G017082F04LogP6 = N3.frac (263260335560026426564908893878566659623610991917882365515599266837890415165203067093116011306746636793426372321380205529781031015869140625) (2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561) := rfl
  have hBridge2 : q11EdgeS002G017082F04LogP5 = N3.frac (3288424375590189730870300161855808340792734685465834017741867339104374960266970540483379088469456005733262197265625) (667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449) := rfl
  have hBridge3 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hInt4 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge8 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge10 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge9.trans hBridge8
  have hInt11 : (667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3288424375590189730870300161855808340792734685465834017741867339104374960266970540483379088469456005733262197265625 : Int) * (80056679276006703535225 : Int) * (2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561 : Int) = (263260335560026426564908893878566659623610991917882365515599266837890415165203067093116011306746636793426372321380205529781031015869140625 : Int) * 667017464069054843109525536609241251777057571112229535973380760800786858429096757670656987096637325155437282125133833311449 * 3671363965395287993914489 := rfl
  have hBridge15 : (q11EdgeS002G017082F04LogP5 * (q11EdgeS002G017082F04LogY ^ 2)) = N3.frac (263260335560026426564908893878566659623610991917882365515599266837890415165203067093116011306746636793426372321380205529781031015869140625) (2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263260335560026426564908893878566659623610991917882365515599266837890415165203067093116011306746636793426372321380205529781031015869140625 : Int) * 2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561 = (263260335560026426564908893878566659623610991917882365515599266837890415165203067093116011306746636793426372321380205529781031015869140625 : Int) * 2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561 := rfl
  have hBridge19 : (q11EdgeS002G017082F04LogP5 * (q11EdgeS002G017082F04LogY ^ 2)) = q11EdgeS002G017082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04LogY ^ 2) 5 q11EdgeS002G017082F04LogP5 q11EdgeS002G017082F04LogP6 q11EdgeS002G017082F04LogP5_exact hBridge19
def q11EdgeS002G017082F04LogPositive : QI := ⟨((4245624284023 : Rat) / 1099511627776), ((66337879439 : Rat) / 17179869184)⟩
theorem q11EdgeS002G017082F04LogPositive_exact : logPos q11EdgeS002G017082F04LogArgument q11EdgeS002G017082F04LogK = q11EdgeS002G017082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082F04LogArgument q11EdgeS002G017082F04LogK q11EdgeS002G017082F04LogDown q11EdgeS002G017082F04LogUp q11EdgeS002G017082F04LogY q11EdgeS002G017082F04LogH0 q11EdgeS002G017082F04LogP6 q11EdgeS002G017082F04LogPositive
    q11EdgeS002G017082F04LogDown_exact q11EdgeS002G017082F04LogUp_exact q11EdgeS002G017082F04LogY_exact q11EdgeS002G017082F04LogH0_exact q11EdgeS002G017082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F04LogDown = N3.frac (816568737291) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082F04LogUp = N3.frac (204142184323) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G017082F04LogY = N3.frac (-282942890485) (1916080365067) := rfl
  have hBridge7 : q11EdgeS002G017082F04LogH0 = N3.frac (465647602937221869029629465530510431944224207871138971034022460725311997609659017351378866132891922192212965388278027900079132) (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157) := rfl
  have hBridge8 : q11EdgeS002G017082F04LogP6 = N3.frac (263260335560026426564908893878566659623610991917882365515599266837890415165203067093116011306746636793426372321380205529781031015869140625) (2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816568737291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816568737290 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916080365067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916080365066 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282942890485 : Int) * 1 < (0 : Int) * 1916080365067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282942890484 rfl
  have hBridge16 : q11EdgeS002G017082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082F04LogY) = N3.frac (282942890485) (1916080365067) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282942890485) (1916080365067))
  have hInt18 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282942890485 : Int) * (465647602937221869029629465530510431944224207871138971034022460725311997609659017351378866132891922192212965388278027900079132 : Int) * (885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519 : Int) = (-131751678722469131618997463085728295571744675675969548873495004314032166207126333124643905283982314597172454185652645550863864368309859020 : Int) * 1916080365067 * 462243102599855006274901196870204187481500896780775068429552867234945292891364053065765292057969666332718036512717746484834157 := rfl
  have hBridge22 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0) = N3.frac (-131751678722469131618997463085728295571744675675969548873495004314032166207126333124643905283982314597172454185652645550863864368309859020) (885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-131751678722469131618997463085728295571744675675969548873495004314032166207126333124643905283982314597172454185652645550863864368309859020 : Int) * (885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519 : Int) = (-263503357444938263237994926171456591143489351351939097746990008628064332414252666249287810567964629194344908371305291101727728736619718040 : Int) * 1 * 885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0)) = N3.frac (-263503357444938263237994926171456591143489351351939097746990008628064332414252666249287810567964629194344908371305291101727728736619718040) (885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4692220000777601162931808212010267201143066485918700612366720006850723665937134647093010990258721607566150545110223661147666457109337591712553552998482460630587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282942890485 : Int) * (263260335560026426564908893878566659623610991917882365515599266837890415165203067093116011306746636793426372321380205529781031015869140625 : Int) * (4692220000777601162931808212010267201143066485918700612366720006850723665937134647093010990258721607566150545110223661147666457109337591712553552998482460630587 : Int) = (74487640293404908355260911904685773262655636206463610259192943916059519986519234595313630884564835395884509631639114717259625664753450552950439453125 : Int) * 1916080365067 * 2448863881872474217878827039393196740734683278427873683008098916607384074166659452263550963822471868495998564194352963554660093054695733223010684561 := rfl
  have hBridge32 : ((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) = N3.frac (74487640293404908355260911904685773262655636206463610259192943916059519986519234595313630884564835395884509631639114717259625664753450552950439453125) (4692220000777601162931808212010267201143066485918700612366720006850723665937134647093010990258721607566150545110223661147666457109337591712553552998482460630587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916080365067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282942890485 : Int) * (-282942890485 : Int) * (3671363965395287993914489 : Int) = (80056679276006703535225 : Int) * 1916080365067 * 1916080365067 := rfl
  have hBridge37 : (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) = N3.frac (80056679276006703535225) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082F04LogY ^ 2) = (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogY) := pow_two q11EdgeS002G017082F04LogY
  have hBridge39 : (q11EdgeS002G017082F04LogY ^ 2) = N3.frac (80056679276006703535225) (3671363965395287993914489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3671363965395287993914489 - (80056679276006703535225 : Int) * 1) * (3671363965395287993914489 : Int) = (3591307286119281290379264 : Int) * 1 * 3671363965395287993914489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2)) = N3.frac (3591307286119281290379264) (3671363965395287993914489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4692220000777601162931808212010267201143066485918700612366720006850723665937134647093010990258721607566150545110223661147666457109337591712553552998482460630587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3671363965395287993914489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4589902836030283174105944293488080193798925787991628051232342658322770335669285813126765873982486130090716786258972771582421965585704666058381676930595828006912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3591307286119281290379264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (74487640293404908355260911904685773262655636206463610259192943916059519986519234595313630884564835395884509631639114717259625664753450552950439453125 : Int) * 3671363965395287993914489 * (4589902836030283174105944293488080193798925787991628051232342658322770335669285813126765873982486130090716786258972771582421965585704666058381676930595828006912 : Int) = (74487640293404908355260911904685773262655636206463610259192943916059519986519234595313630884564835395884509631639114717259625664753450552950439453125 : Int) * 4692220000777601162931808212010267201143066485918700612366720006850723665937134647093010990258721607566150545110223661147666457109337591712553552998482460630587 * (3591307286119281290379264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2))) = N3.frac (74487640293404908355260911904685773262655636206463610259192943916059519986519234595313630884564835395884509631639114717259625664753450552950439453125) (4589902836030283174105944293488080193798925787991628051232342658322770335669285813126765873982486130090716786258972771582421965585704666058381676930595828006912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4589902836030283174105944293488080193798925787991628051232342658322770335669285813126765873982486130090716786258972771582421965585704666058381676930595828006912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2294951418015141587052972146744040096899462893995814025616171329161385167834642906563382936991243065045358393129486385791210982792852333029190838465297914003456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (74487640293404908355260911904685773262655636206463610259192943916059519986519234595313630884564835395884509631639114717259625664753450552950439453125 : Int) * (2294951418015141587052972146744040096899462893995814025616171329161385167834642906563382936991243065045358393129486385791210982792852333029190838465297914003456 : Int) = (74487640293404908355260911904685773262655636206463610259192943916059519986519234595313630884564835395884509631639114717259625664753450552950439453125 : Int) * 1 * 4589902836030283174105944293488080193798925787991628051232342658322770335669285813126765873982486130090716786258972771582421965585704666058381676930595828006912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2)))) = N3.frac (74487640293404908355260911904685773262655636206463610259192943916059519986519234595313630884564835395884509631639114717259625664753450552950439453125) (2294951418015141587052972146744040096899462893995814025616171329161385167834642906563382936991243065045358393129486385791210982792852333029190838465297914003456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G017082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G017082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G017082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G017082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204142184323 : Int) * 1099511627776 - (816568737291 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G017082F04LogUp - q11EdgeS002G017082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816568737291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816568737291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816568737291 : Int) = (1 : Int) * 1099511627776 * (816568737291 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082F04LogUp - q11EdgeS002G017082F04LogDown) / q11EdgeS002G017082F04LogDown) = N3.frac (1) (816568737291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2294951418015141587052972146744040096899462893995814025616171329161385167834642906563382936991243065045358393129486385791210982792852333029190838465297914003456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-263503357444938263237994926171456591143489351351939097746990008628064332414252666249287810567964629194344908371305291101727728736619718040 : Int) * 2294951418015141587052972146744040096899462893995814025616171329161385167834642906563382936991243065045358393129486385791210982792852333029190838465297914003456 - (74487640293404908355260911904685773262655636206463610259192943916059519986519234595313630884564835395884509631639114717259625664753450552950439453125 : Int) * 885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519) * (176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112 : Int) = (-52573418200674445473819833929908913454561770653653491181286491739236145175437284869610240496540972125563243728971593006425705212952785789808092079177895634708545 : Int) * 885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519 * 2294951418015141587052972146744040096899462893995814025616171329161385167834642906563382936991243065045358393129486385791210982792852333029190838465297914003456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2))))) = N3.frac (-52573418200674445473819833929908913454561770653653491181286491739236145175437284869610240496540972125563243728971593006425705212952785789808092079177895634708545) (176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52573418200674445473819833929908913454561770653653491181286491739236145175437284869610240496540972125563243728971593006425705212952785789808092079177895634708545 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112) * (84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000 : Int) = (325368904243476973805261283601079385655659324266050661627685642929466944415183989770301675166938412716613056587638500159029425018176546497713381065146374346731200431755724016587 : Int) * 176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2))))) + ((q11EdgeS002G017082F04LogK : Rat) * L2.lo)) = N3.frac (325368904243476973805261283601079385655659324266050661627685642929466944415183989770301675166938412716613056587638500159029425018176546497713381065146374346731200431755724016587) (84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2294951418015141587052972146744040096899462893995814025616171329161385167834642906563382936991243065045358393129486385791210982792852333029190838465297914003456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (19634584354129544689230983922143454162362071426408631108049465816158517547029722645042276238702857334276955141218939078435916186116625515916410506869771042029568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-263503357444938263237994926171456591143489351351939097746990008628064332414252666249287810567964629194344908371305291101727728736619718040 : Int) * 2294951418015141587052972146744040096899462893995814025616171329161385167834642906563382936991243065045358393129486385791210982792852333029190838465297914003456 + (74487640293404908355260911904685773262655636206463610259192943916059519986519234595313630884564835395884509631639114717259625664753450552950439453125 : Int) * 885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519) * (19634584354129544689230983922143454162362071426408631108049465816158517547029722645042276238702857334276955141218939078435916186116625515916410506869771042029568 : Int) = (-5841490909911483207626164227022081446804462396800502578387899528813381312484902087965142040984741441037806564222819835905920171832755937492895632669280884325255 : Int) * 885694932779232917244480261058416077364386349612795378183709564223110559663058074769852321366172393993606554487663655272990587523511193519 * 2294951418015141587052972146744040096899462893995814025616171329161385167834642906563382936991243065045358393129486385791210982792852333029190838465297914003456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2))))) = N3.frac (-5841490909911483207626164227022081446804462396800502578387899528813381312484902087965142040984741441037806564222819835905920171832755937492895632669280884325255) (19634584354129544689230983922143454162362071426408631108049465816158517547029722645042276238702857334276955141218939078435916186116625515916410506869771042029568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19634584354129544689230983922143454162362071426408631108049465816158517547029722645042276238702857334276955141218939078435916186116625515916410506869771042029568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816568737291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5841490909911483207626164227022081446804462396800502578387899528813381312484902087965142040984741441037806564222819835905920171832755937492895632669280884325255 : Int) * 816568737291 + (1 : Int) * 19634584354129544689230983922143454162362071426408631108049465816158517547029722645042276238702857334276955141218939078435916186116625515916410506869771042029568) * (176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112 : Int) = (-52573418188986941784801467091090262000709619241016255387012402587412791807625236146287802068888401626576602972880368490250696234645825658205949052010854129686463 : Int) * 19634584354129544689230983922143454162362071426408631108049465816158517547029722645042276238702857334276955141218939078435916186116625515916410506869771042029568 * 816568737291 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2))))) + ((q11EdgeS002G017082F04LogUp - q11EdgeS002G017082F04LogDown) / q11EdgeS002G017082F04LogDown)) = N3.frac (-52573418188986941784801467091090262000709619241016255387012402587412791807625236146287802068888401626576602972880368490250696234645825658205949052010854129686463) (176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52573418188986941784801467091090262000709619241016255387012402587412791807625236146287802068888401626576602972880368490250696234645825658205949052010854129686463 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112) * (84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000 : Int) = (325368904249050009851326916609054795576862281678976850248749657845338287764472319789964054610675526441235269795351235722415371557069665757470271601081461208761977489103483089973 : Int) * 176711259187165902203078855299291087461258642837677679972445192345426657923267503805380486148325716008492596270970451705923245675049629643247694561827939378266112 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2))))) + ((q11EdgeS002G017082F04LogUp - q11EdgeS002G017082F04LogDown) / q11EdgeS002G017082F04LogDown)) + ((q11EdgeS002G017082F04LogK : Rat) * L2.hi)) = N3.frac (325368904249050009851326916609054795576862281678976850248749657845338287764472319789964054610675526441235269795351235722415371557069665757470271601081461208761977489103483089973) (84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245624284023 : Int) * 84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000 ≤ (325368904243476973805261283601079385655659324266050661627685642929466944415183989770301675166938412716613056587638500159029425018176546497713381065146374346731200431755724016587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12953956399211686658318410517254487462496414673337838104227487407640909958684276216577094100492198139385130217654458266639145294591011582725707641443816758250115082989193920512 rfl
  have hInt115 : (325368904243476973805261283601079385655659324266050661627685642929466944415183989770301675166938412716613056587638500159029425018176546497713381065146374346731200431755724016587 : Int) * 1099511627776 < ((4245624284023 : Int)+1) * 84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71308538254092366745096723578553106579928093820885603960270075165518621598049572262398433733601713989298244316461548444330419942001104603057532944754961097749884917010806079487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2))))) + ((q11EdgeS002G017082F04LogK : Rat) * L2.lo))) = N3.frac (4245624284023) 1099511627776 := root129_rdn_cert (4245624284023 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245624284096 : Int)-1) * 84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000 < (325368904249050009851326916609054795576862281678976850248749657845338287764472319789964054610675526441235269795351235722415371557069665757470271601081461208761977489103483089973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73672276025266910743306908261831317559611237174953890708047405507958108953516093863094410029130379534138440865628480177717298841353529404568763378543422460839995167503493890047 rfl
  have hInt119 : (325368904249050009851326916609054795576862281678976850248749657845338287764472319789964054610675526441235269795351235722415371557069665757470271601081461208761977489103483089973 : Int) * 1099511627776 ≤ (4245624284096 : Int) * 84262494653304053403415134095807594042424508494223442064497562573159531556733848478975527834093912128683374534116006710969565236592116185783240586198777856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10590218628037142660108225833976276482813271319269551356450157065201422603217754615881117804963532594544933668487526533252266395238586781214477207655355395160004832496506109952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2))))) + ((q11EdgeS002G017082F04LogUp - q11EdgeS002G017082F04LogDown) / q11EdgeS002G017082F04LogDown)) + ((q11EdgeS002G017082F04LogK : Rat) * L2.hi))) = N3.frac (4245624284096) 1099511627776 := root129_rup_cert (4245624284096 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082F04LogPositive.lo = N3.frac (4245624284023) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G017082F04LogPositive.hi = N3.frac (66337879439) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245624284023 : Int) * 1099511627776 = (4245624284023 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2))))) + ((q11EdgeS002G017082F04LogK : Rat) * L2.lo))) = q11EdgeS002G017082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245624284096 : Int) * 17179869184 = (66337879439 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082F04LogY * q11EdgeS002G017082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F04LogY) * q11EdgeS002G017082F04LogP6) / ((1 : Rat) - (q11EdgeS002G017082F04LogY ^ 2))))) + ((q11EdgeS002G017082F04LogUp - q11EdgeS002G017082F04LogDown) / q11EdgeS002G017082F04LogDown)) + ((q11EdgeS002G017082F04LogK : Rat) * L2.hi))) = q11EdgeS002G017082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082F04LogValue : QI := ⟨((4245624284023 : Rat) / 1099511627776), ((66337879439 : Rat) / 17179869184)⟩
theorem q11EdgeS002G017082F04LogValue_exact : logI q11EdgeS002G017082F04LogArgument = q11EdgeS002G017082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082F04LogArgument q11EdgeS002G017082F04LogK q11EdgeS002G017082F04LogPositive q11EdgeS002G017082F04LogValue q11EdgeS002G017082F04LogK_exact q11EdgeS002G017082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F04LogArgument = N3.frac (4693911188711954594384518561763069013880121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (4693911188711954594384518561763069013880121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4693911188711954594384518561763069013880120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082F04LogPositive.lo = N3.frac (4245624284023) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G017082F04LogPositive.hi = N3.frac (66337879439) (17179869184) := rfl
  have hBridge11 : q11EdgeS002G017082F04LogValue.lo = N3.frac (4245624284023) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G017082F04LogValue.hi = N3.frac (66337879439) (17179869184) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4245624284023 : Int) * 1099511627776 = (4245624284023 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G017082F04LogPositive.lo = q11EdgeS002G017082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66337879439 : Int) * 17179869184 = (66337879439 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS002G017082F04LogPositive.hi = q11EdgeS002G017082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082F04AtanMagnitude : Rat := ((2165880089659208459989 : Rat) / 53615538137500000000)
def q11EdgeS002G017082F04AtanReduced : Rat := ((53615538137500000000 : Rat) / 2165880089659208459989)
def q11EdgeS002G017082F04AtanRatio : Rat := ((53615538137500000000 : Rat) / 2165880089659208459989)
def q11EdgeS002G017082F04AtanDown : Rat := ((27217992303 : Rat) / 1099511627776)
def q11EdgeS002G017082F04AtanUp : Rat := ((1701124519 : Rat) / 68719476736)
def q11EdgeS002G017082F04AtanIndex : Nat := 0
theorem q11EdgeS002G017082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082F04AtanArgument = q11EdgeS002G017082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082F04AtanArgument = N3.frac (2165880089659208459989) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (2165880089659208459989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2165880089659208459989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082F04AtanMagnitude = N3.frac (2165880089659208459989) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2165880089659208459989 : Int) * 53615538137500000000 = (2165880089659208459989 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082F04AtanArgument = q11EdgeS002G017082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082F04AtanMagnitude = q11EdgeS002G017082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G017082F04AtanMagnitude = N3.frac (2165880089659208459989) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (2165880089659208459989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112264551521708459988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (2165880089659208459989 : Int) = (53615538137500000000 : Int) * 1 * (2165880089659208459989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082F04AtanMagnitude) = N3.frac (53615538137500000000) (2165880089659208459989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082F04AtanReduced = N3.frac (53615538137500000000) (2165880089659208459989) := rfl
  have hInt14 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 2165880089659208459989 = (53615538137500000000 : Int) * 2165880089659208459989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082F04AtanMagnitude) = q11EdgeS002G017082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082F04AtanIndex_exact : atIdx q11EdgeS002G017082F04AtanReduced = q11EdgeS002G017082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G017082F04AtanReduced = N3.frac (53615538137500000000) (2165880089659208459989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2165880089659208459989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2165880089659208459988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53615538137500000000 : Int) * 8 < (1 : Int) * 2165880089659208459989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1736955784559208459988 rfl
  have hBridge13 : q11EdgeS002G017082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082F04AtanIndex]
theorem q11EdgeS002G017082F04AtanRatio_exact : (q11EdgeS002G017082F04AtanReduced - (q11EdgeS002G017082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082F04AtanReduced * ((q11EdgeS002G017082F04AtanIndex : Rat) / 4)) = q11EdgeS002G017082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G017082F04AtanReduced = N3.frac (53615538137500000000) (2165880089659208459989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 1 - (0 : Int) * 2165880089659208459989) * (2165880089659208459989 : Int) = (53615538137500000000 : Int) * 2165880089659208459989 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082F04AtanReduced - ((q11EdgeS002G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (53615538137500000000) (2165880089659208459989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2165880089659208459989 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082F04AtanReduced * ((q11EdgeS002G017082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082F04AtanReduced * ((q11EdgeS002G017082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53615538137500000000 : Int) * 1 * (2165880089659208459989 : Int) = (53615538137500000000 : Int) * 2165880089659208459989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082F04AtanReduced - ((q11EdgeS002G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082F04AtanReduced * ((q11EdgeS002G017082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53615538137500000000) (2165880089659208459989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082F04AtanRatio = N3.frac (53615538137500000000) (2165880089659208459989) := rfl
  have hInt35 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2165880089659208459989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53615538137500000000 : Int) * 2165880089659208459989 = (53615538137500000000 : Int) * 2165880089659208459989 := rfl
  have hBridge38 : ((q11EdgeS002G017082F04AtanReduced - ((q11EdgeS002G017082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082F04AtanReduced * ((q11EdgeS002G017082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082F04AtanDown_exact : rdn q11EdgeS002G017082F04AtanRatio = q11EdgeS002G017082F04AtanDown := by
  have hBridge1 : q11EdgeS002G017082F04AtanRatio = N3.frac (53615538137500000000) (2165880089659208459989) := rfl
  have hInt2 : 0 < (2165880089659208459989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27217992303 : Int) * 2165880089659208459989 ≤ (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2083546550146914535333 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 < ((27217992303 : Int)+1) * 2165880089659208459989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82333539512293924655 rfl
  have hBridge5 : (rdn q11EdgeS002G017082F04AtanRatio) = N3.frac (27217992303) 1099511627776 := root129_rdn_cert (27217992303 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27217992303 : Int) * 1099511627776 = (27217992303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082F04AtanRatio) = q11EdgeS002G017082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082F04AtanUp_exact : rup q11EdgeS002G017082F04AtanRatio = q11EdgeS002G017082F04AtanUp := by
  have hBridge1 : q11EdgeS002G017082F04AtanRatio = N3.frac (53615538137500000000) (2165880089659208459989) := rfl
  have hInt2 : 0 < (2165880089659208459989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27217992304 : Int)-1) * 2165880089659208459989 < (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2083546550146914535332 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 ≤ (27217992304 : Int) * 2165880089659208459989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82333539512293924656 rfl
  have hBridge5 : (rup q11EdgeS002G017082F04AtanRatio) = N3.frac (27217992304) 1099511627776 := root129_rup_cert (27217992304 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082F04AtanUp = N3.frac (1701124519) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27217992304 : Int) * 68719476736 = (1701124519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082F04AtanRatio) = q11EdgeS002G017082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082F04AtanH0 : Rat := ((993963205594725825995809438349942548466823487966050748630610049710178356319910763477035308938677488167366134005294624140797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G017082F04AtanH1 : Rat := ((822052781963382633373222353978978887147854475949303591997639412846035559663111358688475034501414121 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G017082F04AtanH2 : Rat := ((135987703397233679106846082788808480097166507941515440254011260603257696957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G017082F04AtanH3 : Rat := ((16068859536612185020619968450120820348153198110151 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G017082F04AtanH4 : Rat := ((13291516643815865416573655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G017082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082F04AtanP1 : Rat := ((740819105006167243809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G017082F04AtanP2 : Rat := ((548812946342138649077838376786199648828481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G017082F04AtanP3 : Rat := ((406571115724980841041380905404750122484766892030380423550124129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G017082F04AtanP4 : Rat := ((301195650072739155998796180944592717989473644919664228495606414991738845835756767361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G017082F04AtanP5 : Rat := ((223131491918637353453692398804296692888862648262520514918430104301986844212336791577194608259336980518049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G017082F04AtanP6 : Rat := ((165300072141855763317261211577305575395103249335588265398558912126420723851913424526156829660785006594159072785689691308008641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G017082F04AtanH6_exact : hsum (-q11EdgeS002G017082F04AtanDown ^ 2) 6 0 = q11EdgeS002G017082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge8 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (-740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082F04AtanH5_exact : hsum (-q11EdgeS002G017082F04AtanDown ^ 2) 5 1 = q11EdgeS002G017082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge8 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (-740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-740819105006167243809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH6)) = q11EdgeS002G017082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F04AtanDown ^ 2) 5 0 q11EdgeS002G017082F04AtanH6 q11EdgeS002G017082F04AtanH5 q11EdgeS002G017082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3f34eb3cf78e4cfd : q11EdgeS002G017082F04AtanH4 = N3.frac (13291516643815865416573655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanH4_exact : hsum (-q11EdgeS002G017082F04AtanDown ^ 2) 4 2 = q11EdgeS002G017082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge8 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (-740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F04AtanH4 = N3.frac (13291516643815865416573655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f34eb3cf78e4cfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-740819105006167243809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-740819105006167243809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH5) = N3.frac (-740819105006167243809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-740819105006167243809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291516643815865416573655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH5)) = N3.frac (13291516643815865416573655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291516643815865416573655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291516643815865416573655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH5)) = q11EdgeS002G017082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F04AtanDown ^ 2) 4 1 q11EdgeS002G017082F04AtanH5 q11EdgeS002G017082F04AtanH4 q11EdgeS002G017082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1e559fc26606d1a3 : q11EdgeS002G017082F04AtanH3 = N3.frac (16068859536612185020619968450120820348153198110151) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanH3_exact : hsum (-q11EdgeS002G017082F04AtanDown ^ 2) 3 3 = q11EdgeS002G017082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge8 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (-740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F04AtanH3 = N3.frac (16068859536612185020619968450120820348153198110151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e559fc26606d1a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F04AtanH4 = N3.frac (13291516643815865416573655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f34eb3cf78e4cfd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-740819105006167243809 : Int) * (13291516643815865416573655 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1094067718249582802937815679756124008865694655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH4) = N3.frac (-1094067718249582802937815679756124008865694655) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1094067718249582802937815679756124008865694655 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068859536612185020619968450120820348153198110151 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH4)) = N3.frac (16068859536612185020619968450120820348153198110151) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068859536612185020619968450120820348153198110151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068859536612185020619968450120820348153198110151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH4)) = q11EdgeS002G017082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F04AtanDown ^ 2) 3 2 q11EdgeS002G017082F04AtanH4 q11EdgeS002G017082F04AtanH3 q11EdgeS002G017082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_281911bd83892f23 : q11EdgeS002G017082F04AtanH2 = N3.frac (135987703397233679106846082788808480097166507941515440254011260603257696957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanH2_exact : hsum (-q11EdgeS002G017082F04AtanDown ^ 2) 2 4 = q11EdgeS002G017082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge8 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (-740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F04AtanH2 = N3.frac (135987703397233679106846082788808480097166507941515440254011260603257696957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_281911bd83892f23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F04AtanH3 = N3.frac (16068859536612185020619968450120820348153198110151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e559fc26606d1a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-740819105006167243809 : Int) * (16068859536612185020619968450120820348153198110151 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-11904118140382854213564953679249124309950423581443904270483379254805159 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH3) = N3.frac (-11904118140382854213564953679249124309950423581443904270483379254805159) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-11904118140382854213564953679249124309950423581443904270483379254805159 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135987703397233679106846082788808480097166507941515440254011260603257696957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH3)) = N3.frac (135987703397233679106846082788808480097166507941515440254011260603257696957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135987703397233679106846082788808480097166507941515440254011260603257696957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135987703397233679106846082788808480097166507941515440254011260603257696957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH3)) = q11EdgeS002G017082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F04AtanDown ^ 2) 2 3 q11EdgeS002G017082F04AtanH3 q11EdgeS002G017082F04AtanH2 q11EdgeS002G017082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da09c6286175b62f : q11EdgeS002G017082F04AtanH1 = N3.frac (822052781963382633373222353978978887147854475949303591997639412846035559663111358688475034501414121) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanH1_exact : hsum (-q11EdgeS002G017082F04AtanDown ^ 2) 1 5 = q11EdgeS002G017082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge8 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (-740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F04AtanH1 = N3.frac (822052781963382633373222353978978887147854475949303591997639412846035559663111358688475034501414121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da09c6286175b62f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F04AtanH2 = N3.frac (135987703397233679106846082788808480097166507941515440254011260603257696957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_281911bd83892f23
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-740819105006167243809 : Int) * (135987703397233679106846082788808480097166507941515440254011260603257696957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-100742288722582782953667632099558991395588386002574810657202055173011587478417690121789656389213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH2) = N3.frac (-100742288722582782953667632099558991395588386002574810657202055173011587478417690121789656389213) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-100742288722582782953667632099558991395588386002574810657202055173011587478417690121789656389213 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822052781963382633373222353978978887147854475949303591997639412846035559663111358688475034501414121 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH2)) = N3.frac (822052781963382633373222353978978887147854475949303591997639412846035559663111358688475034501414121) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822052781963382633373222353978978887147854475949303591997639412846035559663111358688475034501414121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822052781963382633373222353978978887147854475949303591997639412846035559663111358688475034501414121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH2)) = q11EdgeS002G017082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F04AtanDown ^ 2) 1 4 q11EdgeS002G017082F04AtanH2 q11EdgeS002G017082F04AtanH1 q11EdgeS002G017082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce2bbaadad2087c1 : q11EdgeS002G017082F04AtanH0 = N3.frac (993963205594725825995809438349942548466823487966050748630610049710178356319910763477035308938677488167366134005294624140797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanH0_exact : hsum (-q11EdgeS002G017082F04AtanDown ^ 2) 0 6 = q11EdgeS002G017082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge8 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (-740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F04AtanH0 = N3.frac (993963205594725825995809438349942548466823487966050748630610049710178356319910763477035308938677488167366134005294624140797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce2bbaadad2087c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F04AtanH1 = N3.frac (822052781963382633373222353978978887147854475949303591997639412846035559663111358688475034501414121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da09c6286175b62f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-740819105006167243809 : Int) * (822052781963382633373222353978978887147854475949303591997639412846035559663111358688475034501414121 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-202997468733981021719442871217023150113242273200303809193802557970978156573096455378152074175576935456587204213160808963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH1) = N3.frac (-202997468733981021719442871217023150113242273200303809193802557970978156573096455378152074175576935456587204213160808963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-202997468733981021719442871217023150113242273200303809193802557970978156573096455378152074175576935456587204213160808963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993963205594725825995809438349942548466823487966050748630610049710178356319910763477035308938677488167366134005294624140797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH1)) = N3.frac (993963205594725825995809438349942548466823487966050748630610049710178356319910763477035308938677488167366134005294624140797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993963205594725825995809438349942548466823487966050748630610049710178356319910763477035308938677488167366134005294624140797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993963205594725825995809438349942548466823487966050748630610049710178356319910763477035308938677488167366134005294624140797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082F04AtanDown ^ 2)) * q11EdgeS002G017082F04AtanH1)) = q11EdgeS002G017082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F04AtanDown ^ 2) 0 5 q11EdgeS002G017082F04AtanH1 q11EdgeS002G017082F04AtanH0 q11EdgeS002G017082F04AtanH1_exact hBridge33
theorem q11EdgeS002G017082F04AtanP0_exact : (q11EdgeS002G017082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G017082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20b8e5e3a745d0c5 : q11EdgeS002G017082F04AtanP1 = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanP1_exact : (q11EdgeS002G017082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G017082F04AtanP1 = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20b8e5e3a745d0c5
  have hBridge2 : q11EdgeS002G017082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge10 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (740819105006167243809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F04AtanP0 * (q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (740819105006167243809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (740819105006167243809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F04AtanP0 * (q11EdgeS002G017082F04AtanDown ^ 2)) = q11EdgeS002G017082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04AtanDown ^ 2) 0 q11EdgeS002G017082F04AtanP0 q11EdgeS002G017082F04AtanP1 q11EdgeS002G017082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6441c95f03b5672f : q11EdgeS002G017082F04AtanP2 = N3.frac (548812946342138649077838376786199648828481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanP2_exact : (q11EdgeS002G017082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G017082F04AtanP2 = N3.frac (548812946342138649077838376786199648828481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6441c95f03b5672f
  have hBridge2 : q11EdgeS002G017082F04AtanP1 = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20b8e5e3a745d0c5
  have hBridge3 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge10 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (740819105006167243809 : Int) * (740819105006167243809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (548812946342138649077838376786199648828481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F04AtanP1 * (q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (548812946342138649077838376786199648828481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (548812946342138649077838376786199648828481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (548812946342138649077838376786199648828481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F04AtanP1 * (q11EdgeS002G017082F04AtanDown ^ 2)) = q11EdgeS002G017082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04AtanDown ^ 2) 1 q11EdgeS002G017082F04AtanP1 q11EdgeS002G017082F04AtanP2 q11EdgeS002G017082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4c821a2a0debb696 : q11EdgeS002G017082F04AtanP3 = N3.frac (406571115724980841041380905404750122484766892030380423550124129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanP3_exact : (q11EdgeS002G017082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G017082F04AtanP3 = N3.frac (406571115724980841041380905404750122484766892030380423550124129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c821a2a0debb696
  have hBridge2 : q11EdgeS002G017082F04AtanP2 = N3.frac (548812946342138649077838376786199648828481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6441c95f03b5672f
  have hBridge3 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge10 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (548812946342138649077838376786199648828481 : Int) * (740819105006167243809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (406571115724980841041380905404750122484766892030380423550124129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F04AtanP2 * (q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (406571115724980841041380905404750122484766892030380423550124129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (406571115724980841041380905404750122484766892030380423550124129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (406571115724980841041380905404750122484766892030380423550124129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F04AtanP2 * (q11EdgeS002G017082F04AtanDown ^ 2)) = q11EdgeS002G017082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04AtanDown ^ 2) 2 q11EdgeS002G017082F04AtanP2 q11EdgeS002G017082F04AtanP3 q11EdgeS002G017082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f6341d122362fe3 : q11EdgeS002G017082F04AtanP4 = N3.frac (301195650072739155998796180944592717989473644919664228495606414991738845835756767361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanP4_exact : (q11EdgeS002G017082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G017082F04AtanP4 = N3.frac (301195650072739155998796180944592717989473644919664228495606414991738845835756767361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f6341d122362fe3
  have hBridge2 : q11EdgeS002G017082F04AtanP3 = N3.frac (406571115724980841041380905404750122484766892030380423550124129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c821a2a0debb696
  have hBridge3 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge10 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (406571115724980841041380905404750122484766892030380423550124129 : Int) * (740819105006167243809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (301195650072739155998796180944592717989473644919664228495606414991738845835756767361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F04AtanP3 * (q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (301195650072739155998796180944592717989473644919664228495606414991738845835756767361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301195650072739155998796180944592717989473644919664228495606414991738845835756767361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (301195650072739155998796180944592717989473644919664228495606414991738845835756767361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F04AtanP3 * (q11EdgeS002G017082F04AtanDown ^ 2)) = q11EdgeS002G017082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04AtanDown ^ 2) 3 q11EdgeS002G017082F04AtanP3 q11EdgeS002G017082F04AtanP4 q11EdgeS002G017082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f315130b5e0d1255 : q11EdgeS002G017082F04AtanP5 = N3.frac (223131491918637353453692398804296692888862648262520514918430104301986844212336791577194608259336980518049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanP5_exact : (q11EdgeS002G017082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G017082F04AtanP5 = N3.frac (223131491918637353453692398804296692888862648262520514918430104301986844212336791577194608259336980518049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f315130b5e0d1255
  have hBridge2 : q11EdgeS002G017082F04AtanP4 = N3.frac (301195650072739155998796180944592717989473644919664228495606414991738845835756767361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f6341d122362fe3
  have hBridge3 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge10 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301195650072739155998796180944592717989473644919664228495606414991738845835756767361 : Int) * (740819105006167243809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (223131491918637353453692398804296692888862648262520514918430104301986844212336791577194608259336980518049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F04AtanP4 * (q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (223131491918637353453692398804296692888862648262520514918430104301986844212336791577194608259336980518049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223131491918637353453692398804296692888862648262520514918430104301986844212336791577194608259336980518049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (223131491918637353453692398804296692888862648262520514918430104301986844212336791577194608259336980518049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F04AtanP4 * (q11EdgeS002G017082F04AtanDown ^ 2)) = q11EdgeS002G017082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04AtanDown ^ 2) 4 q11EdgeS002G017082F04AtanP4 q11EdgeS002G017082F04AtanP5 q11EdgeS002G017082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d1c0443c09772254 : q11EdgeS002G017082F04AtanP6 = N3.frac (165300072141855763317261211577305575395103249335588265398558912126420723851913424526156829660785006594159072785689691308008641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanP6_exact : (q11EdgeS002G017082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G017082F04AtanP6 = N3.frac (165300072141855763317261211577305575395103249335588265398558912126420723851913424526156829660785006594159072785689691308008641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d1c0443c09772254
  have hBridge2 : q11EdgeS002G017082F04AtanP5 = N3.frac (223131491918637353453692398804296692888862648262520514918430104301986844212336791577194608259336980518049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f315130b5e0d1255
  have hBridge3 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27217992303 : Int) * (27217992303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (740819105006167243809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F04AtanDown ^ 2) = (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanDown) := pow_two q11EdgeS002G017082F04AtanDown
  have hBridge10 : (q11EdgeS002G017082F04AtanDown ^ 2) = N3.frac (740819105006167243809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223131491918637353453692398804296692888862648262520514918430104301986844212336791577194608259336980518049 : Int) * (740819105006167243809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (165300072141855763317261211577305575395103249335588265398558912126420723851913424526156829660785006594159072785689691308008641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F04AtanP5 * (q11EdgeS002G017082F04AtanDown ^ 2)) = N3.frac (165300072141855763317261211577305575395103249335588265398558912126420723851913424526156829660785006594159072785689691308008641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165300072141855763317261211577305575395103249335588265398558912126420723851913424526156829660785006594159072785689691308008641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (165300072141855763317261211577305575395103249335588265398558912126420723851913424526156829660785006594159072785689691308008641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F04AtanP5 * (q11EdgeS002G017082F04AtanDown ^ 2)) = q11EdgeS002G017082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F04AtanDown ^ 2) 5 q11EdgeS002G017082F04AtanP5 q11EdgeS002G017082F04AtanP6 q11EdgeS002G017082F04AtanP5_exact hBridge19
def q11EdgeS002G017082F04AtanSeries : QI := ⟨((425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553 : Rat) / (5005 * 2 ^ 520)), ((425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G017082F04AtanShifted : QI := ⟨((425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553 : Rat) / (5005 * 2 ^ 520)), ((425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G017082F04AtanPositive : QI := ⟨((506587576378518063581117290058226550160129606633272463477837004234027620974126838182309659949637806097319699410916123463927189852358764923200716296991329001720643429079156173 : Rat) / (95462799072265625 * 2 ^ 520)), ((506587576378816074437434651062687948797123148222430833795646506411262443525798847360718563928596239741337096184990249569911641760041437057983918509161185346101877264852482611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G017082F04AtanValue : QI := ⟨((212487048935 : Rat) / 137438953472), ((849948195741 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_dac0d11e53fea548 : q11EdgeS002G017082F04AtanSeries.lo = N3.frac (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79fc492ae88ae3d1 : q11EdgeS002G017082F04AtanSeries.hi = N3.frac (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanSeries_exact : atser q11EdgeS002G017082F04AtanRatio = q11EdgeS002G017082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082F04AtanRatio q11EdgeS002G017082F04AtanDown q11EdgeS002G017082F04AtanUp q11EdgeS002G017082F04AtanH0 q11EdgeS002G017082F04AtanP6 q11EdgeS002G017082F04AtanSeries
    q11EdgeS002G017082F04AtanDown_exact q11EdgeS002G017082F04AtanUp_exact q11EdgeS002G017082F04AtanH0_exact q11EdgeS002G017082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F04AtanDown = N3.frac (27217992303) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082F04AtanUp = N3.frac (1701124519) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G017082F04AtanH0 = N3.frac (993963205594725825995809438349942548466823487966050748630610049710178356319910763477035308938677488167366134005294624140797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce2bbaadad2087c1
  have hBridge7 : q11EdgeS002G017082F04AtanP6 = N3.frac (165300072141855763317261211577305575395103249335588265398558912126420723851913424526156829660785006594159072785689691308008641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d1c0443c09772254
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27217992303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27217992303 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27217992303 : Int) * (993963205594725825995809438349942548466823487966050748630610049710178356319910763477035308938677488167366134005294624140797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (27053682879342454069349258603263489304662206146319582401535332123206081883072522565964800555952150971938745011138975641111490734285491 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanH0) = N3.frac (27053682879342454069349258603263489304662206146319582401535332123206081883072522565964800555952150971938745011138975641111490734285491) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27217992303 : Int) * (165300072141855763317261211577305575395103249335588265398558912126420723851913424526156829660785006594159072785689691308008641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4499136091242374890105405403751557640582906424306331271595097697548972624741068100575308011878128410417625887838518786567825192995490223 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanP6) = N3.frac (4499136091242374890105405403751557640582906424306331271595097697548972624741068100575308011878128410417625887838518786567825192995490223) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4499136091242374890105405403751557640582906424306331271595097697548972624741068100575308011878128410417625887838518786567825192995490223 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4499136091242374890105405403751557640582906424306331271595097697548972624741068100575308011878128410417625887838518786567825192995490223 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanP6) / (13 : Rat)) = N3.frac (4499136091242374890105405403751557640582906424306331271595097697548972624741068100575308011878128410417625887838518786567825192995490223) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27053682879342454069349258603263489304662206146319582401535332123206081883072522565964800555952150971938745011138975641111490734285491 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4499136091242374890105405403751557640582906424306331271595097697548972624741068100575308011878128410417625887838518786567825192995490223 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanH0) - ((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanP6) / (13 : Rat))) = N3.frac (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27053682879342454069349258603263489304662206146319582401535332123206081883072522565964800555952150971938745011138975641111490734285491 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4499136091242374890105405403751557640582906424306331271595097697548972624741068100575308011878128410417625887838518786567825192995490223 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (425176644730543384227692450691173677688634240497972735735518026219480590518082418627554362631901792386227321206555597148969852776510003669107497325063187337263 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanH0) + ((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanP6) / (13 : Rat))) = N3.frac (425176644730543384227692450691173677688634240497972735735518026219480590518082418627554362631901792386227321206555597148969852776510003669107497325063187337263) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1701124519 : Int) * 1099511627776 - (27217992303 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G017082F04AtanUp - q11EdgeS002G017082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((425176644730543384227692450691173677688634240497972735735518026219480590518082418627554362631901792386227321206555597148969852776510003669107497325063187337263 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanH0) + ((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G017082F04AtanUp - q11EdgeS002G017082F04AtanDown)) = N3.frac (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082F04AtanSeries.lo = N3.frac (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dac0d11e53fea548
  have hBridge52 : q11EdgeS002G017082F04AtanSeries.hi = N3.frac (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79fc492ae88ae3d1
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanH0) - ((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanP6) / (13 : Rat))) = q11EdgeS002G017082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanH0) + ((q11EdgeS002G017082F04AtanDown * q11EdgeS002G017082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G017082F04AtanUp - q11EdgeS002G017082F04AtanDown)) = q11EdgeS002G017082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f5ffafe6c7be2897 : q11EdgeS002G017082F04AtanShifted.lo = N3.frac (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4d76e937d0d576f : q11EdgeS002G017082F04AtanShifted.hi = N3.frac (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanShifted_exact : atanS q11EdgeS002G017082F04AtanReduced = q11EdgeS002G017082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082F04AtanReduced q11EdgeS002G017082F04AtanRatio q11EdgeS002G017082F04AtanIndex q11EdgeS002G017082F04AtanSeries q11EdgeS002G017082F04AtanShifted
    q11EdgeS002G017082F04AtanIndex_exact q11EdgeS002G017082F04AtanRatio_exact q11EdgeS002G017082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F04AtanSeries.lo = N3.frac (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dac0d11e53fea548
  have hBridge5 : q11EdgeS002G017082F04AtanSeries.hi = N3.frac (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79fc492ae88ae3d1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082F04AtanSeries.lo) = N3.frac (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082F04AtanSeries.hi) = N3.frac (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082F04AtanShifted.lo = N3.frac (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5ffafe6c7be2897
  have hBridge17 : q11EdgeS002G017082F04AtanShifted.hi = N3.frac (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4d76e937d0d576f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082F04AtanSeries.lo) = q11EdgeS002G017082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082F04AtanSeries.hi) = q11EdgeS002G017082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1d4df86fde66fef2 : q11EdgeS002G017082F04AtanPositive.lo = N3.frac (506587576378518063581117290058226550160129606633272463477837004234027620974126838182309659949637806097319699410916123463927189852358764923200716296991329001720643429079156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be47f67de4fc8ec8 : q11EdgeS002G017082F04AtanPositive.hi = N3.frac (506587576378816074437434651062687948797123148222430833795646506411262443525798847360718563928596239741337096184990249569911641760041437057983918509161185346101877264852482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F04AtanPositive_exact : atanP q11EdgeS002G017082F04AtanMagnitude = q11EdgeS002G017082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082F04AtanMagnitude q11EdgeS002G017082F04AtanReduced q11EdgeS002G017082F04AtanShifted q11EdgeS002G017082F04AtanPositive
    q11EdgeS002G017082F04AtanReduced_exact q11EdgeS002G017082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F04AtanMagnitude = N3.frac (2165880089659208459989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (2165880089659208459989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112264551521708459988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082F04AtanShifted.lo = N3.frac (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5ffafe6c7be2897
  have hBridge24 : q11EdgeS002G017082F04AtanShifted.hi = N3.frac (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4d76e937d0d576f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (425176644746167735722023991809238571823749037858244469439556206829530671101007404180347289560603924432060098522210530939232492924101720787382335193021169668143 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506587576378518063581117290058226550160129606633272463477837004234027620974126838182309659949637806097319699410916123463927189852358764923200716296991329001720643429079156173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082F04AtanShifted.hi) = N3.frac (506587576378518063581117290058226550160129606633272463477837004234027620974126838182309659949637806097319699410916123463927189852358764923200716296991329001720643429079156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (425176644730543384224228115900917049023253078337084036352269188272764715438954193400441653710851169948784334037409438272948280842874344203450271926456659865553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506587576378816074437434651062687948797123148222430833795646506411262443525798847360718563928596239741337096184990249569911641760041437057983918509161185346101877264852482611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082F04AtanShifted.lo) = N3.frac (506587576378816074437434651062687948797123148222430833795646506411262443525798847360718563928596239741337096184990249569911641760041437057983918509161185346101877264852482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082F04AtanPositive.lo = N3.frac (506587576378518063581117290058226550160129606633272463477837004234027620974126838182309659949637806097319699410916123463927189852358764923200716296991329001720643429079156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d4df86fde66fef2
  have hBridge46 : q11EdgeS002G017082F04AtanPositive.hi = N3.frac (506587576378816074437434651062687948797123148222430833795646506411262443525798847360718563928596239741337096184990249569911641760041437057983918509161185346101877264852482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be47f67de4fc8ec8
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506587576378518063581117290058226550160129606633272463477837004234027620974126838182309659949637806097319699410916123463927189852358764923200716296991329001720643429079156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506587576378518063581117290058226550160129606633272463477837004234027620974126838182309659949637806097319699410916123463927189852358764923200716296991329001720643429079156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082F04AtanShifted.hi) = q11EdgeS002G017082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506587576378816074437434651062687948797123148222430833795646506411262443525798847360718563928596239741337096184990249569911641760041437057983918509161185346101877264852482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506587576378816074437434651062687948797123148222430833795646506411262443525798847360718563928596239741337096184990249569911641760041437057983918509161185346101877264852482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082F04AtanShifted.lo) = q11EdgeS002G017082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082F04AtanValue_exact : atanI q11EdgeS002G017082F04AtanArgument = q11EdgeS002G017082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082F04AtanArgument q11EdgeS002G017082F04AtanMagnitude q11EdgeS002G017082F04AtanPositive q11EdgeS002G017082F04AtanValue
    q11EdgeS002G017082F04AtanMagnitude_exact q11EdgeS002G017082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F04AtanArgument = N3.frac (2165880089659208459989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (2165880089659208459989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2165880089659208459989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082F04AtanPositive.lo = N3.frac (506587576378518063581117290058226550160129606633272463477837004234027620974126838182309659949637806097319699410916123463927189852358764923200716296991329001720643429079156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d4df86fde66fef2
  have hBridge10 : q11EdgeS002G017082F04AtanPositive.hi = N3.frac (506587576378816074437434651062687948797123148222430833795646506411262443525798847360718563928596239741337096184990249569911641760041437057983918509161185346101877264852482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be47f67de4fc8ec8
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1699896391480 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506587576378518063581117290058226550160129606633272463477837004234027620974126838182309659949637806097319699410916123463927189852358764923200716296991329001720643429079156173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 98889745792740805939320633594813811607843583152540301920084737224273337769854397557505585094217035662137345003724412320606265680589416136706454989282113528901416527748661248 rfl
  have hInt13 : (506587576378518063581117290058226550160129606633272463477837004234027620974126838182309659949637806097319699410916123463927189852358764923200716296991329001720643429079156173 : Int) * 1099511627776 < ((1699896391480 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 228776654057662995248999655057628863529042285656370483507192728722149655250253525386309751147605970468666412077444350787416381699653711707931730622414424071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G017082F04AtanPositive.lo) = N3.frac (1699896391480) 1099511627776 := root129_rdn_cert (1699896391480 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1699896391482 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506587576378816074437434651062687948797123148222430833795646506411262443525798847360718563928596239741337096184990249569911641760041437057983918509161185346101877264852482611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 98889747666758255614979158460767779965631296333757698064483065657255026958532882250360877829245280655627297998216661175946937285141821456711135588276822207319828135344603135 rfl
  have hInt17 : (506587576378816074437434651062687948797123148222430833795646506411262443525798847360718563928596239741337096184990249569911641760041437057983918509161185346101877264852482611 : Int) * 1099511627776 ≤ (1699896391482 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 228776652183645545573341130191674895171254572475153087362794400289167966061575040693454458412577725475176459082952101932075710095101306387927050023419715392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G017082F04AtanPositive.hi) = N3.frac (1699896391482) 1099511627776 := root129_rup_cert (1699896391482 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082F04AtanValue.lo = N3.frac (212487048935) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G017082F04AtanValue.hi = N3.frac (849948195741) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699896391480 : Int) * 137438953472 = (212487048935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082F04AtanPositive.lo) = q11EdgeS002G017082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699896391482 : Int) * 549755813888 = (849948195741 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082F04AtanPositive.hi) = q11EdgeS002G017082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082F04 : EV := ⟨⟨((3671371179043 : Rat) / 549755813888), ((3671371179169 : Rat) / 549755813888)⟩, ⟨((4245624284023 : Rat) / 2199023255552), ((66337879439 : Rat) / 34359738368)⟩, ⟨((212487048935 : Rat) / 137438953472), ((849948195741 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G017082F04AtU_exact : edge q11EdgeS002G017082F04U q11EdgeS002G017082Y = q11EdgeS002G017082F04 := by
  refine q11Edge082_exact q11EdgeS002G017082F04U q11EdgeS002G017082Y q11EdgeS002G017082F04LogArgument q11EdgeS002G017082F04AtanArgument q11EdgeS002G017082F04LogValue q11EdgeS002G017082F04AtanValue q11EdgeS002G017082F04
    q11EdgeS002G017082F04LogArgument_exact q11EdgeS002G017082F04AtanArgument_exact q11EdgeS002G017082F04LogValue_exact q11EdgeS002G017082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F04U = N3.frac (2165880089659208459989) (314254124249208805000) := rfl
  have hBridge5 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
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
  have hInt17 : 0 < (314254124249208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314254124249208804999 rfl
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (2165880089659208459989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2165880089659208459989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082F04LogValue.lo = N3.frac (4245624284023) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G017082F04LogValue.hi = N3.frac (66337879439) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4245624284023 : Int) * (2199023255552 : Int) = (4245624284023 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.lo) = N3.frac (4245624284023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (66337879439 : Int) * (34359738368 : Int) = (66337879439 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.hi) = N3.frac (66337879439) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082F04AtanValue.lo = N3.frac (212487048935) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G017082F04AtanValue.hi = N3.frac (849948195741) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4245624284023 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046601028471 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.lo) - (1 : Rat)) = N3.frac (2046601028471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691052127377137854131323535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2165880089659208459989 : Int) * (2046601028471 : Int) * (691052127377137854131323535360000 : Int) = (4432692419041397726109271453346819 : Int) * 314254124249208805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.lo) - (1 : Rat))) = N3.frac (4432692419041397726109271453346819) (691052127377137854131323535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269942237256694474270048256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (212487048935 : Int) * (269942237256694474270048256 : Int) = (71203796724370757866015625 : Int) * 62850824849841761 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082F04AtanValue.lo) = N3.frac (71203796724370757866015625) (269942237256694474270048256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691052127377137854131323535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269942237256694474270048256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691052127377137854131323535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4432692419041397726109271453346819 : Int) * 269942237256694474270048256 + (71203796724370757866015625 : Int) * 691052127377137854131323535360000) * (691052127377137854131323535360000 : Int) = (4614974138655786866246271453346819 : Int) * 691052127377137854131323535360000 * 269942237256694474270048256 := rfl
  have hBridge57 : ((q11EdgeS002G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F04AtanValue.lo)) = N3.frac (4614974138655786866246271453346819) (691052127377137854131323535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((66337879439 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (31978141071 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.hi) - (1 : Rat)) = N3.frac (31978141071) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10797689490267778970801930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2165880089659208459989 : Int) * (31978141071 : Int) * (10797689490267778970801930240000 : Int) = (69260819049992296447724901108219 : Int) * 314254124249208805000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS002G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.hi) - (1 : Rat))) = N3.frac (69260819049992296447724901108219) (10797689490267778970801930240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (849948195741 : Int) * (1079768949026777897080193024 : Int) = (284815186897818128577421875 : Int) * 62850824849841761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082F04AtanValue.hi) = N3.frac (284815186897818128577421875) (1079768949026777897080193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10797689490267778970801930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10797689490267778970801930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((69260819049992296447724901108219 : Int) * 1079768949026777897080193024 + (284815186897818128577421875 : Int) * 10797689490267778970801930240000) * (10797689490267778970801930240000 : Int) = (72108970918970477733499119858219 : Int) * 10797689490267778970801930240000 * 1079768949026777897080193024 := rfl
  have hBridge77 : ((q11EdgeS002G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F04AtanValue.hi)) = N3.frac (72108970918970477733499119858219) (10797689490267778970801930240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691052127377137854131323535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7342742358086 : Int) * 691052127377137854131323535360000 ≤ (4614974138655786866246271453346819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15696578831443414645598840684544 rfl
  have hInt80 : (4614974138655786866246271453346819 : Int) * 1099511627776 < ((7342742358086 : Int)+1) * 691052127377137854131323535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675355548545694439485724694675455 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F04AtanValue.lo))) = N3.frac (7342742358086) 1099511627776 := root129_rdn_cert (7342742358086 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10797689490267778970801930240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7342742358338 : Int)-1) * 10797689490267778970801930240000 < (72108970918970477733499119858219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10005801138760485004342611410943 rfl
  have hInt84 : (72108970918970477733499119858219 : Int) * 1099511627776 ≤ (7342742358338 : Int) * 10797689490267778970801930240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 791888351507293966459318829056 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F04AtanValue.hi))) = N3.frac (7342742358338) 1099511627776 := root129_rup_cert (7342742358338 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082F04.g.lo = N3.frac (3671371179043) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7342742358086 : Int) * 549755813888 = (3671371179043 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F04AtanValue.lo))) = q11EdgeS002G017082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082F04.g.hi = N3.frac (3671371179169) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7342742358338 : Int) * 549755813888 = (3671371179169 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F04AtanValue.hi))) = q11EdgeS002G017082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082F04.l.lo = N3.frac (4245624284023) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4245624284023 : Int) * 2199023255552 = (4245624284023 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.lo) = q11EdgeS002G017082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082F04.l.hi = N3.frac (66337879439) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (66337879439 : Int) * 34359738368 = (66337879439 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F04LogValue.hi) = q11EdgeS002G017082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082F04.a.lo = N3.frac (212487048935) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212487048935 : Int) * 137438953472 = (212487048935 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G017082F04AtanValue.lo = q11EdgeS002G017082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082F04.a.hi = N3.frac (849948195741) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849948195741 : Int) * 549755813888 = (849948195741 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G017082F04AtanValue.hi = q11EdgeS002G017082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082F04_exact : edge (q11EdgeS002G017082X + frequencyEdge 4) q11EdgeS002G017082Y = q11EdgeS002G017082F04 := by
  rw [q11EdgeS002G017082F04U_exact]
  exact q11EdgeS002G017082F04AtU_exact

end Li2Lean.P0.Q11Data
end
