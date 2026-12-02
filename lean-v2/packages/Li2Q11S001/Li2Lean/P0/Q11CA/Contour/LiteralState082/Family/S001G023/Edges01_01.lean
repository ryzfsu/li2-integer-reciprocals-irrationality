/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G023.Coordinates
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
def q11EdgeS001G023082P01U : Rat := ((317211283855421743247 : Rat) / 156621222666752202500)
def q11EdgeS001G023082P01LogArgument : Rat := ((100927174978129201021302833121736390103009 : Rat) / 24530207389628373898041409538601006250000)
def q11EdgeS001G023082P01AtanArgument : Rat := ((317211283855421743247 : Rat) / 17440652881250000000)
theorem q11EdgeS001G023082P01U_exact : q11EdgeS001G023082X - pinnedEdge 1 = q11EdgeS001G023082P01U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 32 - (12 : Int) * 313242445333504405000) * (156621222666752202500 : Int) = (317211283855421743247 : Int) * 313242445333504405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G023082X - pinnedEdge 1) = N3.frac (317211283855421743247) (156621222666752202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082P01U = N3.frac (317211283855421743247) (156621222666752202500) := rfl
  have hInt9 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317211283855421743247 : Int) * 156621222666752202500 = (317211283855421743247 : Int) * 156621222666752202500 := rfl
  have hBridge12 : (q11EdgeS001G023082X - pinnedEdge 1) = q11EdgeS001G023082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082P01LogArgument_exact : q11EdgeS001G023082P01U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082P01LogArgument := by
  have hBridge1 : q11EdgeS001G023082P01U = N3.frac (317211283855421743247) (156621222666752202500) := rfl
  have hInt2 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317211283855421743247 : Int) * (317211283855421743247 : Int) * (24530207389628373898041409538601006250000 : Int) = (100622998605204947094701270621736390103009 : Int) * 156621222666752202500 * 156621222666752202500 := rfl
  have hBridge6 : (q11EdgeS001G023082P01U * q11EdgeS001G023082P01U) = N3.frac (100622998605204947094701270621736390103009) (24530207389628373898041409538601006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01U ^ 2) = (q11EdgeS001G023082P01U * q11EdgeS001G023082P01U) := pow_two q11EdgeS001G023082P01U
  have hBridge8 : (q11EdgeS001G023082P01U ^ 2) = N3.frac (100622998605204947094701270621736390103009) (24530207389628373898041409538601006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt10 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976261152500000 : Int) * (6976261152500000 : Int) * (3924833182340539823686625526176161 : Int) = (48668219667880628256250000000000 : Int) * 62648489066700881 * 62648489066700881 := rfl
  have hBridge14 : (q11EdgeS001G023082Y * q11EdgeS001G023082Y) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G023082Y ^ 2) = (q11EdgeS001G023082Y * q11EdgeS001G023082Y) := pow_two q11EdgeS001G023082Y
  have hBridge16 : (q11EdgeS001G023082Y ^ 2) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := hBridge15.trans hBridge14
  have hInt17 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100622998605204947094701270621736390103009 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 24530207389628373898041409538601006250000) * (24530207389628373898041409538601006250000 : Int) = (100927174978129201021302833121736390103009 : Int) * 24530207389628373898041409538601006250000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082P01U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (100927174978129201021302833121736390103009) (24530207389628373898041409538601006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082P01LogArgument = N3.frac (100927174978129201021302833121736390103009) (24530207389628373898041409538601006250000) := rfl
  have hInt23 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100927174978129201021302833121736390103009 : Int) * 24530207389628373898041409538601006250000 = (100927174978129201021302833121736390103009 : Int) * 24530207389628373898041409538601006250000 := rfl
  have hBridge26 : ((q11EdgeS001G023082P01U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082P01AtanArgument_exact : q11EdgeS001G023082P01U / q11EdgeS001G023082Y = q11EdgeS001G023082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G023082P01U = N3.frac (317211283855421743247) (156621222666752202500) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317211283855421743247 : Int) * 62648489066700881 * (17440652881250000000 : Int) = (317211283855421743247 : Int) * 156621222666752202500 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082P01U / q11EdgeS001G023082Y) = N3.frac (317211283855421743247) (17440652881250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082P01AtanArgument = N3.frac (317211283855421743247) (17440652881250000000) := rfl
  have hInt10 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317211283855421743247 : Int) * 17440652881250000000 = (317211283855421743247 : Int) * 17440652881250000000 := rfl
  have hBridge13 : (q11EdgeS001G023082P01U / q11EdgeS001G023082Y) = q11EdgeS001G023082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082P01LogK : Int := 2
def q11EdgeS001G023082P01LogDown : Rat := ((141369833177 : Rat) / 137438953472)
def q11EdgeS001G023082P01LogUp : Rat := ((1130958665417 : Rat) / 1099511627776)
def q11EdgeS001G023082P01LogY : Rat := ((3930879705 : Rat) / 278808786649)
theorem q11EdgeS001G023082P01LogK_exact : logRed q11EdgeS001G023082P01LogArgument = q11EdgeS001G023082P01LogK := by
  have hBridge1 : q11EdgeS001G023082P01LogArgument = N3.frac (100927174978129201021302833121736390103009) (24530207389628373898041409538601006250000) := rfl
  have hInt2 : (24530207389628373898041409538601006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10062608206347698860553730576068149825889 : Int) * 100927174978129201021302833121736390103009 + (-41401631997934729225218528135943810058580 : Int) * 24530207389628373898041409538601006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082P01LogArgument.num = (100927174978129201021302833121736390103009 : Int) ∧ q11EdgeS001G023082P01LogArgument.den = (24530207389628373898041409538601006250000 : Nat) := N3.canonical hInt2 (10062608206347698860553730576068149825889) (-41401631997934729225218528135943810058580) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100927174978129201021302833121736390103009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100927174978129201021302833121736390103009 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100927174978129201021302833121736390103009 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24530207389628373898041409538601006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24530207389628373898041409538601006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24530207389628373898041409538601006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100927174978129201021302833121736390103009 : Int) * 1 * (98120829558513495592165638154404025000000 : Int) = (100927174978129201021302833121736390103009 : Int) * 24530207389628373898041409538601006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082P01LogArgument / pow2z (2 : Int)) = N3.frac (100927174978129201021302833121736390103009) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100927174978129201021302833121736390103009 : Int) * 3 ≤ (4 : Int) * 98120829558513495592165638154404025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89701793299666379304754053252406929690973 rfl
  have hBridge42 : (q11EdgeS001G023082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt45 : (2 : Int) * 98120829558513495592165638154404025000000 ≤ (100927174978129201021302833121736390103009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106539865817360611879577223056401120309027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G023082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G023082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100927174978129201021302833121736390103009 : Int) - (Nat.log2 24530207389628373898041409538601006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G023082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G023082P01LogDown_exact : rdn (q11EdgeS001G023082P01LogArgument / pow2z q11EdgeS001G023082P01LogK) = q11EdgeS001G023082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P01LogArgument = N3.frac (100927174978129201021302833121736390103009) (24530207389628373898041409538601006250000) := rfl
  have hInt10 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100927174978129201021302833121736390103009 : Int) * 1 * (98120829558513495592165638154404025000000 : Int) = (100927174978129201021302833121736390103009 : Int) * 24530207389628373898041409538601006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P01LogArgument / pow2z q11EdgeS001G023082P01LogK) = N3.frac (100927174978129201021302833121736390103009) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98120829558513495592165638154404025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1130958665416 : Int) * 98120829558513495592165638154404025000000 ≤ (100927174978129201021302833121736390103009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28787558430350945602120392874862505577984 rfl
  have hInt18 : (100927174978129201021302833121736390103009 : Int) * 1099511627776 < ((1130958665416 : Int)+1) * 98120829558513495592165638154404025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69333271128162549990045245279541519422015 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082P01LogArgument / pow2z q11EdgeS001G023082P01LogK)) = N3.frac (1130958665416) 1099511627776 := root129_rdn_cert (1130958665416 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P01LogDown = N3.frac (141369833177) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130958665416 : Int) * 137438953472 = (141369833177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082P01LogArgument / pow2z q11EdgeS001G023082P01LogK)) = q11EdgeS001G023082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P01LogUp_exact : rup (q11EdgeS001G023082P01LogArgument / pow2z q11EdgeS001G023082P01LogK) = q11EdgeS001G023082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P01LogArgument = N3.frac (100927174978129201021302833121736390103009) (24530207389628373898041409538601006250000) := rfl
  have hInt10 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100927174978129201021302833121736390103009 : Int) * 1 * (98120829558513495592165638154404025000000 : Int) = (100927174978129201021302833121736390103009 : Int) * 24530207389628373898041409538601006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P01LogArgument / pow2z q11EdgeS001G023082P01LogK) = N3.frac (100927174978129201021302833121736390103009) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98120829558513495592165638154404025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1130958665417 : Int)-1) * 98120829558513495592165638154404025000000 < (100927174978129201021302833121736390103009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28787558430350945602120392874862505577983 rfl
  have hInt18 : (100927174978129201021302833121736390103009 : Int) * 1099511627776 ≤ (1130958665417 : Int) * 98120829558513495592165638154404025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69333271128162549990045245279541519422016 rfl
  have hBridge19 : (rup (q11EdgeS001G023082P01LogArgument / pow2z q11EdgeS001G023082P01LogK)) = N3.frac (1130958665417) 1099511627776 := root129_rup_cert (1130958665417 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P01LogUp = N3.frac (1130958665417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130958665417 : Int) * 1099511627776 = (1130958665417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082P01LogArgument / pow2z q11EdgeS001G023082P01LogK)) = q11EdgeS001G023082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P01LogY_exact : logCoordinate q11EdgeS001G023082P01LogDown = q11EdgeS001G023082P01LogY := by
  have hBridge1 : q11EdgeS001G023082P01LogDown = N3.frac (141369833177) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((141369833177 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (3930879705 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082P01LogDown - (1 : Rat)) = N3.frac (3930879705) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((141369833177 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (278808786649 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082P01LogDown + (1 : Rat)) = N3.frac (278808786649) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3930879705 : Int) * 137438953472 * (278808786649 : Int) = (3930879705 : Int) * 137438953472 * (278808786649 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082P01LogDown - (1 : Rat)) / (q11EdgeS001G023082P01LogDown + (1 : Rat))) = N3.frac (3930879705) (278808786649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082P01LogDown = ((q11EdgeS001G023082P01LogDown - (1 : Rat)) / (q11EdgeS001G023082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082P01LogDown = N3.frac (3930879705) (278808786649) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt23 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3930879705 : Int) * 278808786649 = (3930879705 : Int) * 278808786649 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082P01LogDown = q11EdgeS001G023082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082P01LogH0 : Rat := ((218566736531069923165095610790883026359260544432204877255068576022498070717709280195549679644372471896862847819673052 : Rat) / 218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077)
def q11EdgeS001G023082P01LogH1 : Rat := ((2811863131929119975206586915101492137798546927790140808029522749023619305416981073329248765357 : Rat) / 8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031)
def q11EdgeS001G023082P01LogH2 : Rat := ((36173549994182586839272577764856115217134042030052400279899853477229152 : Rat) / 180842069370335943258895848370943937981255482680904339816991448669026385)
def q11EdgeS001G023082P01LogH3 : Rat := ((66479180996887493359216623673777429278629089111 : Rat) / 465282320539481426733428375599870634022969256877)
def q11EdgeS001G023082P01LogH4 : Rat := ((855216800976860235124436 : Rat) / 7695699611756072464270899)
def q11EdgeS001G023082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P01LogP1 : Rat := ((15451815255180887025 : Rat) / 77734339512687600649201)
def q11EdgeS001G023082P01LogP2 : Rat := ((238758594680240780809685852865813350625 : Rat) / 6042627539473784762771797085712605636661938401)
def q11EdgeS001G023082P01LogP3 : Rat := ((3689253695585694675873104694194001364279523485574838140625 : Rat) / 469719660702171281191937268495958280470793461508842441083094671867601)
def q11EdgeS001G023082P01LogP4 : Rat := ((57005666533683501277893071500436005395711440758166520697188473120489187890625 : Rat) / 36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801)
def q11EdgeS001G023082P01LogP5 : Rat := ((880841027776925281814980227306984583296542507103980400616298570956847635277978402226576181640625 : Rat) / 2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001)
def q11EdgeS001G023082P01LogP6 : Rat := ((13610592830392705519556395941700230325982717903018606492360014040671508652511078413208854371087279044167207275390625 : Rat) / 220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201)
theorem q11EdgeS001G023082P01LogH6_exact : hsum (q11EdgeS001G023082P01LogY ^ 2) 6 0 = q11EdgeS001G023082P01LogH6 := by
  have hBridge1 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt2 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge6 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge8 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082P01LogH5_exact : hsum (q11EdgeS001G023082P01LogY ^ 2) 5 1 = q11EdgeS001G023082P01LogH5 := by
  have hBridge1 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt2 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge6 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge8 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15451815255180887025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77734339512687600649201 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH6)) = q11EdgeS001G023082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 5 0 q11EdgeS001G023082P01LogH6 q11EdgeS001G023082P01LogH5 q11EdgeS001G023082P01LogH6_exact hBridge32
theorem q11EdgeS001G023082P01LogH4_exact : hsum (q11EdgeS001G023082P01LogY ^ 2) 4 2 = q11EdgeS001G023082P01LogH4 := by
  have hBridge1 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt2 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge6 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge8 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P01LogH4 = N3.frac (855216800976860235124436) (7695699611756072464270899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (855077734639563607141211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15451815255180887025 : Int) * (1 : Int) * (855077734639563607141211 : Int) = (15451815255180887025 : Int) * 77734339512687600649201 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH5) = N3.frac (15451815255180887025) (855077734639563607141211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (855077734639563607141211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7695699611756072464270899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 855077734639563607141211 + (15451815255180887025 : Int) * 9) * (7695699611756072464270899 : Int) = (855216800976860235124436 : Int) * 9 * 855077734639563607141211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH5)) = N3.frac (855216800976860235124436) (7695699611756072464270899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7695699611756072464270899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7695699611756072464270899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (855216800976860235124436 : Int) * 7695699611756072464270899 = (855216800976860235124436 : Int) * 7695699611756072464270899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH5)) = q11EdgeS001G023082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 4 1 q11EdgeS001G023082P01LogH5 q11EdgeS001G023082P01LogH4 q11EdgeS001G023082P01LogH5_exact hBridge32
theorem q11EdgeS001G023082P01LogH3_exact : hsum (q11EdgeS001G023082P01LogY ^ 2) 3 3 = q11EdgeS001G023082P01LogH3 := by
  have hBridge1 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt2 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge6 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge8 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P01LogH3 = N3.frac (66479180996887493359216623673777429278629089111) (465282320539481426733428375599870634022969256877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P01LogH4 = N3.frac (855216800976860235124436) (7695699611756072464270899) := rfl
  have hInt19 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7695699611756072464270899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66468902934211632390489767942838662003281322411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15451815255180887025 : Int) * (855216800976860235124436 : Int) * (66468902934211632390489767942838662003281322411 : Int) = (1468294667980138389550818705538182192538100 : Int) * 77734339512687600649201 * 7695699611756072464270899 := rfl
  have hBridge23 : ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH4) = N3.frac (1468294667980138389550818705538182192538100) (66468902934211632390489767942838662003281322411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66468902934211632390489767942838662003281322411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (465282320539481426733428375599870634022969256877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66468902934211632390489767942838662003281322411 + (1468294667980138389550818705538182192538100 : Int) * 7) * (465282320539481426733428375599870634022969256877 : Int) = (66479180996887493359216623673777429278629089111 : Int) * 7 * 66468902934211632390489767942838662003281322411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH4)) = N3.frac (66479180996887493359216623673777429278629089111) (465282320539481426733428375599870634022969256877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (465282320539481426733428375599870634022969256877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (465282320539481426733428375599870634022969256877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66479180996887493359216623673777429278629089111 : Int) * 465282320539481426733428375599870634022969256877 = (66479180996887493359216623673777429278629089111 : Int) * 465282320539481426733428375599870634022969256877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH4)) = q11EdgeS001G023082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 3 2 q11EdgeS001G023082P01LogH4 q11EdgeS001G023082P01LogH3 q11EdgeS001G023082P01LogH4_exact hBridge32
theorem q11EdgeS001G023082P01LogH2_exact : hsum (q11EdgeS001G023082P01LogY ^ 2) 2 4 = q11EdgeS001G023082P01LogH2 := by
  have hBridge1 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt2 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge6 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge8 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P01LogH2 = N3.frac (36173549994182586839272577764856115217134042030052400279899853477229152) (180842069370335943258895848370943937981255482680904339816991448669026385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P01LogH3 = N3.frac (66479180996887493359216623673777429278629089111) (465282320539481426733428375599870634022969256877) := rfl
  have hInt19 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (465282320539481426733428375599870634022969256877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36168413874067188651779169674188787596251096536180867963398289733805277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15451815255180887025 : Int) * (66479180996887493359216623673777429278629089111 : Int) * (36168413874067188651779169674188787596251096536180867963398289733805277 : Int) = (1027224023079637498681618133465524176589098774306463300312748684775 : Int) * 77734339512687600649201 * 465282320539481426733428375599870634022969256877 := rfl
  have hBridge23 : ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH3) = N3.frac (1027224023079637498681618133465524176589098774306463300312748684775) (36168413874067188651779169674188787596251096536180867963398289733805277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36168413874067188651779169674188787596251096536180867963398289733805277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180842069370335943258895848370943937981255482680904339816991448669026385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36168413874067188651779169674188787596251096536180867963398289733805277 + (1027224023079637498681618133465524176589098774306463300312748684775 : Int) * 5) * (180842069370335943258895848370943937981255482680904339816991448669026385 : Int) = (36173549994182586839272577764856115217134042030052400279899853477229152 : Int) * 5 * 36168413874067188651779169674188787596251096536180867963398289733805277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH3)) = N3.frac (36173549994182586839272577764856115217134042030052400279899853477229152) (180842069370335943258895848370943937981255482680904339816991448669026385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180842069370335943258895848370943937981255482680904339816991448669026385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180842069370335943258895848370943937981255482680904339816991448669026385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36173549994182586839272577764856115217134042030052400279899853477229152 : Int) * 180842069370335943258895848370943937981255482680904339816991448669026385 = (36173549994182586839272577764856115217134042030052400279899853477229152 : Int) * 180842069370335943258895848370943937981255482680904339816991448669026385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH3)) = q11EdgeS001G023082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 2 3 q11EdgeS001G023082P01LogH3 q11EdgeS001G023082P01LogH2 q11EdgeS001G023082P01LogH3_exact hBridge32
theorem q11EdgeS001G023082P01LogH1_exact : hsum (q11EdgeS001G023082P01LogY ^ 2) 1 5 = q11EdgeS001G023082P01LogH1 := by
  have hBridge1 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt2 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge6 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge8 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P01LogH1 = N3.frac (2811863131929119975206586915101492137798546927790140808029522749023619305416981073329248765357) (8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P01LogH2 = N3.frac (36173549994182586839272577764856115217134042030052400279899853477229152) (180842069370335943258895848370943937981255482680904339816991448669026385) := rfl
  have hInt19 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180842069370335943258895848370943937981255482680904339816991448669026385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2811527763722139479817134572678101935182298058549988132357732730644551832742302425941319633677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15451815255180887025 : Int) * (36173549994182586839272577764856115217134042030052400279899853477229152 : Int) * (2811527763722139479817134572678101935182298058549988132357732730644551832742302425941319633677 : Int) = (111789402326831796484114141130067538749623080050891890596672793022490891559549129309710560 : Int) * 77734339512687600649201 * 180842069370335943258895848370943937981255482680904339816991448669026385 := rfl
  have hBridge23 : ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH2) = N3.frac (111789402326831796484114141130067538749623080050891890596672793022490891559549129309710560) (2811527763722139479817134572678101935182298058549988132357732730644551832742302425941319633677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2811527763722139479817134572678101935182298058549988132357732730644551832742302425941319633677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2811527763722139479817134572678101935182298058549988132357732730644551832742302425941319633677 + (111789402326831796484114141130067538749623080050891890596672793022490891559549129309710560 : Int) * 3) * (8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031 : Int) = (2811863131929119975206586915101492137798546927790140808029522749023619305416981073329248765357 : Int) * 3 * 2811527763722139479817134572678101935182298058549988132357732730644551832742302425941319633677 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH2)) = N3.frac (2811863131929119975206586915101492137798546927790140808029522749023619305416981073329248765357) (8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2811863131929119975206586915101492137798546927790140808029522749023619305416981073329248765357 : Int) * 8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031 = (2811863131929119975206586915101492137798546927790140808029522749023619305416981073329248765357 : Int) * 8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH2)) = q11EdgeS001G023082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 1 4 q11EdgeS001G023082P01LogH2 q11EdgeS001G023082P01LogH1 q11EdgeS001G023082P01LogH2_exact hBridge32
theorem q11EdgeS001G023082P01LogH0_exact : hsum (q11EdgeS001G023082P01LogY ^ 2) 0 6 = q11EdgeS001G023082P01LogH0 := by
  have hBridge1 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt2 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge6 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge8 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P01LogH0 = N3.frac (218566736531069923165095610790883026359260544432204877255068576022498070717709280195549679644372471896862847819673052) (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P01LogH1 = N3.frac (2811863131929119975206586915101492137798546927790140808029522749023619305416981073329248765357) (8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031) := rfl
  have hInt19 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15451815255180887025 : Int) * (2811863131929119975206586915101492137798546927790140808029522749023619305416981073329248765357 : Int) * (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 : Int) = (14482796545807694389421400831477273118524928673842783459733151499609417873665105478601534600356347591895116930975 : Int) * 77734339512687600649201 * 8434583291166418439451403718034305805546894175649964397073198191933655498226907277823958901031 := rfl
  have hBridge23 : ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH1) = N3.frac (14482796545807694389421400831477273118524928673842783459733151499609417873665105478601534600356347591895116930975) (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 + (14482796545807694389421400831477273118524928673842783459733151499609417873665105478601534600356347591895116930975 : Int) * 1) * (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 : Int) = (218566736531069923165095610790883026359260544432204877255068576022498070717709280195549679644372471896862847819673052 : Int) * 1 * 218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH1)) = N3.frac (218566736531069923165095610790883026359260544432204877255068576022498070717709280195549679644372471896862847819673052) (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (218566736531069923165095610790883026359260544432204877255068576022498070717709280195549679644372471896862847819673052 : Int) * 218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 = (218566736531069923165095610790883026359260544432204877255068576022498070717709280195549679644372471896862847819673052 : Int) * 218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P01LogY ^ 2) * q11EdgeS001G023082P01LogH1)) = q11EdgeS001G023082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 0 5 q11EdgeS001G023082P01LogH1 q11EdgeS001G023082P01LogH0 q11EdgeS001G023082P01LogH1_exact hBridge32
theorem q11EdgeS001G023082P01LogP0_exact : (q11EdgeS001G023082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P01LogP0 := by
  have hBridge1 : q11EdgeS001G023082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082P01LogP1_exact : (q11EdgeS001G023082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P01LogP1 := by
  have hBridge1 : q11EdgeS001G023082P01LogP1 = N3.frac (15451815255180887025) (77734339512687600649201) := rfl
  have hBridge2 : q11EdgeS001G023082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt4 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge8 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge10 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15451815255180887025 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 1 * 77734339512687600649201 := rfl
  have hBridge15 : (q11EdgeS001G023082P01LogP0 * (q11EdgeS001G023082P01LogY ^ 2)) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15451815255180887025 : Int) * 77734339512687600649201 = (15451815255180887025 : Int) * 77734339512687600649201 := rfl
  have hBridge19 : (q11EdgeS001G023082P01LogP0 * (q11EdgeS001G023082P01LogY ^ 2)) = q11EdgeS001G023082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 0 q11EdgeS001G023082P01LogP0 q11EdgeS001G023082P01LogP1 q11EdgeS001G023082P01LogP0_exact hBridge19
theorem q11EdgeS001G023082P01LogP2_exact : (q11EdgeS001G023082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P01LogP2 := by
  have hBridge1 : q11EdgeS001G023082P01LogP2 = N3.frac (238758594680240780809685852865813350625) (6042627539473784762771797085712605636661938401) := rfl
  have hBridge2 : q11EdgeS001G023082P01LogP1 = N3.frac (15451815255180887025) (77734339512687600649201) := rfl
  have hBridge3 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt4 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge8 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge10 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge9.trans hBridge8
  have hInt11 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6042627539473784762771797085712605636661938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15451815255180887025 : Int) * (15451815255180887025 : Int) * (6042627539473784762771797085712605636661938401 : Int) = (238758594680240780809685852865813350625 : Int) * 77734339512687600649201 * 77734339512687600649201 := rfl
  have hBridge15 : (q11EdgeS001G023082P01LogP1 * (q11EdgeS001G023082P01LogY ^ 2)) = N3.frac (238758594680240780809685852865813350625) (6042627539473784762771797085712605636661938401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6042627539473784762771797085712605636661938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6042627539473784762771797085712605636661938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238758594680240780809685852865813350625 : Int) * 6042627539473784762771797085712605636661938401 = (238758594680240780809685852865813350625 : Int) * 6042627539473784762771797085712605636661938401 := rfl
  have hBridge19 : (q11EdgeS001G023082P01LogP1 * (q11EdgeS001G023082P01LogY ^ 2)) = q11EdgeS001G023082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 1 q11EdgeS001G023082P01LogP1 q11EdgeS001G023082P01LogP2 q11EdgeS001G023082P01LogP1_exact hBridge19
theorem q11EdgeS001G023082P01LogP3_exact : (q11EdgeS001G023082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P01LogP3 := by
  have hBridge1 : q11EdgeS001G023082P01LogP3 = N3.frac (3689253695585694675873104694194001364279523485574838140625) (469719660702171281191937268495958280470793461508842441083094671867601) := rfl
  have hBridge2 : q11EdgeS001G023082P01LogP2 = N3.frac (238758594680240780809685852865813350625) (6042627539473784762771797085712605636661938401) := rfl
  have hBridge3 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt4 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge8 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge10 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge9.trans hBridge8
  have hInt11 : (6042627539473784762771797085712605636661938401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469719660702171281191937268495958280470793461508842441083094671867601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238758594680240780809685852865813350625 : Int) * (15451815255180887025 : Int) * (469719660702171281191937268495958280470793461508842441083094671867601 : Int) = (3689253695585694675873104694194001364279523485574838140625 : Int) * 6042627539473784762771797085712605636661938401 * 77734339512687600649201 := rfl
  have hBridge15 : (q11EdgeS001G023082P01LogP2 * (q11EdgeS001G023082P01LogY ^ 2)) = N3.frac (3689253695585694675873104694194001364279523485574838140625) (469719660702171281191937268495958280470793461508842441083094671867601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469719660702171281191937268495958280470793461508842441083094671867601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469719660702171281191937268495958280470793461508842441083094671867601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3689253695585694675873104694194001364279523485574838140625 : Int) * 469719660702171281191937268495958280470793461508842441083094671867601 = (3689253695585694675873104694194001364279523485574838140625 : Int) * 469719660702171281191937268495958280470793461508842441083094671867601 := rfl
  have hBridge19 : (q11EdgeS001G023082P01LogP2 * (q11EdgeS001G023082P01LogY ^ 2)) = q11EdgeS001G023082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 2 q11EdgeS001G023082P01LogP2 q11EdgeS001G023082P01LogP3 q11EdgeS001G023082P01LogP2_exact hBridge19
theorem q11EdgeS001G023082P01LogP4_exact : (q11EdgeS001G023082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P01LogP4 := by
  have hBridge1 : q11EdgeS001G023082P01LogP4 = N3.frac (57005666533683501277893071500436005395711440758166520697188473120489187890625) (36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801) := rfl
  have hBridge2 : q11EdgeS001G023082P01LogP3 = N3.frac (3689253695585694675873104694194001364279523485574838140625) (469719660702171281191937268495958280470793461508842441083094671867601) := rfl
  have hBridge3 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt4 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge8 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge10 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge9.trans hBridge8
  have hInt11 : (469719660702171281191937268495958280470793461508842441083094671867601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3689253695585694675873104694194001364279523485574838140625 : Int) * (15451815255180887025 : Int) * (36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801 : Int) = (57005666533683501277893071500436005395711440758166520697188473120489187890625 : Int) * 469719660702171281191937268495958280470793461508842441083094671867601 * 77734339512687600649201 := rfl
  have hBridge15 : (q11EdgeS001G023082P01LogP3 * (q11EdgeS001G023082P01LogY ^ 2)) = N3.frac (57005666533683501277893071500436005395711440758166520697188473120489187890625) (36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57005666533683501277893071500436005395711440758166520697188473120489187890625 : Int) * 36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801 = (57005666533683501277893071500436005395711440758166520697188473120489187890625 : Int) * 36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801 := rfl
  have hBridge19 : (q11EdgeS001G023082P01LogP3 * (q11EdgeS001G023082P01LogY ^ 2)) = q11EdgeS001G023082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 3 q11EdgeS001G023082P01LogP3 q11EdgeS001G023082P01LogP4 q11EdgeS001G023082P01LogP3_exact hBridge19
theorem q11EdgeS001G023082P01LogP5_exact : (q11EdgeS001G023082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P01LogP5 := by
  have hBridge1 : q11EdgeS001G023082P01LogP5 = N3.frac (880841027776925281814980227306984583296542507103980400616298570956847635277978402226576181640625) (2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001) := rfl
  have hBridge2 : q11EdgeS001G023082P01LogP4 = N3.frac (57005666533683501277893071500436005395711440758166520697188473120489187890625) (36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801) := rfl
  have hBridge3 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt4 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge8 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge10 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge9.trans hBridge8
  have hInt11 : (36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57005666533683501277893071500436005395711440758166520697188473120489187890625 : Int) * (15451815255180887025 : Int) * (2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001 : Int) = (880841027776925281814980227306984583296542507103980400616298570956847635277978402226576181640625 : Int) * 36513347580807006231391358086728596560809065695454391329321204294085088736913018518718436801 * 77734339512687600649201 := rfl
  have hBridge15 : (q11EdgeS001G023082P01LogP4 * (q11EdgeS001G023082P01LogY ^ 2)) = N3.frac (880841027776925281814980227306984583296542507103980400616298570956847635277978402226576181640625) (2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (880841027776925281814980227306984583296542507103980400616298570956847635277978402226576181640625 : Int) * 2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001 = (880841027776925281814980227306984583296542507103980400616298570956847635277978402226576181640625 : Int) * 2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001 := rfl
  have hBridge19 : (q11EdgeS001G023082P01LogP4 * (q11EdgeS001G023082P01LogY ^ 2)) = q11EdgeS001G023082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 4 q11EdgeS001G023082P01LogP4 q11EdgeS001G023082P01LogP5 q11EdgeS001G023082P01LogP4_exact hBridge19
theorem q11EdgeS001G023082P01LogP6_exact : (q11EdgeS001G023082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P01LogP6 := by
  have hBridge1 : q11EdgeS001G023082P01LogP6 = N3.frac (13610592830392705519556395941700230325982717903018606492360014040671508652511078413208854371087279044167207275390625) (220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201) := rfl
  have hBridge2 : q11EdgeS001G023082P01LogP5 = N3.frac (880841027776925281814980227306984583296542507103980400616298570956847635277978402226576181640625) (2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001) := rfl
  have hBridge3 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hInt4 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge8 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge10 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge9.trans hBridge8
  have hInt11 : (2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (880841027776925281814980227306984583296542507103980400616298570956847635277978402226576181640625 : Int) * (15451815255180887025 : Int) * (220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201 : Int) = (13610592830392705519556395941700230325982717903018606492360014040671508652511078413208854371087279044167207275390625 : Int) * 2838340957591222278840340121948721416703143110435467980150764193129850146751111884286637378048988513626895489646001 * 77734339512687600649201 := rfl
  have hBridge15 : (q11EdgeS001G023082P01LogP5 * (q11EdgeS001G023082P01LogY ^ 2)) = N3.frac (13610592830392705519556395941700230325982717903018606492360014040671508652511078413208854371087279044167207275390625) (220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13610592830392705519556395941700230325982717903018606492360014040671508652511078413208854371087279044167207275390625 : Int) * 220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201 = (13610592830392705519556395941700230325982717903018606492360014040671508652511078413208854371087279044167207275390625 : Int) * 220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201 := rfl
  have hBridge19 : (q11EdgeS001G023082P01LogP5 * (q11EdgeS001G023082P01LogY ^ 2)) = q11EdgeS001G023082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01LogY ^ 2) 5 q11EdgeS001G023082P01LogP5 q11EdgeS001G023082P01LogP6 q11EdgeS001G023082P01LogP5_exact hBridge19
def q11EdgeS001G023082P01LogPositive : QI := ⟨((1555252495065 : Rat) / 1099511627776), ((1555252495067 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P01LogPositive_exact : logPos q11EdgeS001G023082P01LogArgument q11EdgeS001G023082P01LogK = q11EdgeS001G023082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082P01LogArgument q11EdgeS001G023082P01LogK q11EdgeS001G023082P01LogDown q11EdgeS001G023082P01LogUp q11EdgeS001G023082P01LogY q11EdgeS001G023082P01LogH0 q11EdgeS001G023082P01LogP6 q11EdgeS001G023082P01LogPositive
    q11EdgeS001G023082P01LogDown_exact q11EdgeS001G023082P01LogUp_exact q11EdgeS001G023082P01LogY_exact q11EdgeS001G023082P01LogH0_exact q11EdgeS001G023082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P01LogDown = N3.frac (141369833177) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G023082P01LogUp = N3.frac (1130958665417) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P01LogY = N3.frac (3930879705) (278808786649) := rfl
  have hBridge7 : q11EdgeS001G023082P01LogH0 = N3.frac (218566736531069923165095610790883026359260544432204877255068576022498070717709280195549679644372471896862847819673052) (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077) := rfl
  have hBridge8 : q11EdgeS001G023082P01LogP6 = N3.frac (13610592830392705519556395941700230325982717903018606492360014040671508652511078413208854371087279044167207275390625) (220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (141369833177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141369833176 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (278808786649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278808786648 rfl
  have hInt15 : (0 : Int) * 278808786649 ≤ (3930879705 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3930879705 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G023082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3930879705 : Int) * (218566736531069923165095610790883026359260544432204877255068576022498070717709280195549679644372471896862847819673052 : Int) * (60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973 : Int) = (859159548818064862905583700842461087344597312915804900403965173870087289585898193610844667033315367240061021662856299842209660 : Int) * 278808786649 * 218552253734524115470706189390051549086142019503531034471608842870998461299835615090071078109772115549270952702742077 := rfl
  have hBridge21 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0) = N3.frac (859159548818064862905583700842461087344597312915804900403965173870087289585898193610844667033315367240061021662856299842209660) (60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (859159548818064862905583700842461087344597312915804900403965173870087289585898193610844667033315367240061021662856299842209660 : Int) * (60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973 : Int) = (1718319097636129725811167401684922174689194625831609800807930347740174579171796387221689334066630734480122043325712599684419320 : Int) * 1 * 60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0)) = N3.frac (1718319097636129725811167401684922174689194625831609800807930347740174579171796387221689334066630734480122043325712599684419320) (60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (61515411486471633248059545896162745079419384167359052912567069821491359201939682846309904280889164272314981973689955531085911673790671219734134371449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3930879705 : Int) * (13610592830392705519556395941700230325982717903018606492360014040671508652511078413208854371087279044167207275390625 : Int) * (61515411486471633248059545896162745079419384167359052912567069821491359201939682846309904280889164272314981973689955531085911673790671219734134371449 : Int) = (53501603130009193306865717410173798582230999985715998498199216745990677933887695422146289573607523978388673705361353759765625 : Int) * 278808786649 * 220636559650162911419526845129227106173587342619471351783477018955976422850286304881633437522693647538377089455434967800866281061273495201 := rfl
  have hBridge31 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) = N3.frac (53501603130009193306865717410173798582230999985715998498199216745990677933887695422146289573607523978388673705361353759765625) (61515411486471633248059545896162745079419384167359052912567069821491359201939682846309904280889164272314981973689955531085911673790671219734134371449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (278808786649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3930879705 : Int) * (3930879705 : Int) * (77734339512687600649201 : Int) = (15451815255180887025 : Int) * 278808786649 * 278808786649 := rfl
  have hBridge36 : (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) = N3.frac (15451815255180887025) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G023082P01LogY ^ 2) = (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogY) := pow_two q11EdgeS001G023082P01LogY
  have hBridge38 : (q11EdgeS001G023082P01LogY ^ 2) = N3.frac (15451815255180887025) (77734339512687600649201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77734339512687600649201 - (15451815255180887025 : Int) * 1) * (77734339512687600649201 : Int) = (77718887697432419762176 : Int) * 1 * 77734339512687600649201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2)) = N3.frac (77718887697432419762176) (77734339512687600649201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (61515411486471633248059545896162745079419384167359052912567069821491359201939682846309904280889164272314981973689955531085911673790671219734134371449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77734339512687600649201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (61503183624504911967574551780570201845993824024798269243721142948665564602331216761090865862486655266669260511136740382097999290670258951837632692224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77718887697432419762176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (53501603130009193306865717410173798582230999985715998498199216745990677933887695422146289573607523978388673705361353759765625 : Int) * 77734339512687600649201 * (61503183624504911967574551780570201845993824024798269243721142948665564602331216761090865862486655266669260511136740382097999290670258951837632692224 : Int) = (53501603130009193306865717410173798582230999985715998498199216745990677933887695422146289573607523978388673705361353759765625 : Int) * 61515411486471633248059545896162745079419384167359052912567069821491359201939682846309904280889164272314981973689955531085911673790671219734134371449 * (77718887697432419762176 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2))) = N3.frac (53501603130009193306865717410173798582230999985715998498199216745990677933887695422146289573607523978388673705361353759765625) (61503183624504911967574551780570201845993824024798269243721142948665564602331216761090865862486655266669260511136740382097999290670258951837632692224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (61503183624504911967574551780570201845993824024798269243721142948665564602331216761090865862486655266669260511136740382097999290670258951837632692224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (30751591812252455983787275890285100922996912012399134621860571474332782301165608380545432931243327633334630255568370191048999645335129475918816346112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (53501603130009193306865717410173798582230999985715998498199216745990677933887695422146289573607523978388673705361353759765625 : Int) * (30751591812252455983787275890285100922996912012399134621860571474332782301165608380545432931243327633334630255568370191048999645335129475918816346112 : Int) = (53501603130009193306865717410173798582230999985715998498199216745990677933887695422146289573607523978388673705361353759765625 : Int) * 1 * 61503183624504911967574551780570201845993824024798269243721142948665564602331216761090865862486655266669260511136740382097999290670258951837632692224 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2)))) = N3.frac (53501603130009193306865717410173798582230999985715998498199216745990677933887695422146289573607523978388673705361353759765625) (30751591812252455983787275890285100922996912012399134621860571474332782301165608380545432931243327633334630255568370191048999645335129475918816346112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G023082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G023082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G023082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G023082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1130958665417 : Int) * 137438953472 - (141369833177 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G023082P01LogUp - q11EdgeS001G023082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1130958665416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141369833177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1130958665416 : Int) = (1 : Int) * 1099511627776 * (141369833177 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G023082P01LogUp - q11EdgeS001G023082P01LogDown) / q11EdgeS001G023082P01LogDown) = N3.frac (1) (1130958665416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (30751591812252455983787275890285100922996912012399134621860571474332782301165608380545432931243327633334630255568370191048999645335129475918816346112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1718319097636129725811167401684922174689194625831609800807930347740174579171796387221689334066630734480122043325712599684419320 : Int) * 30751591812252455983787275890285100922996912012399134621860571474332782301165608380545432931243327633334630255568370191048999645335129475918816346112 - (53501603130009193306865717410173798582230999985715998498199216745990677933887695422146289573607523978388673705361353759765625 : Int) * 60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973) * (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 : Int) = (66772924488767889732787788206478041376803396796182910421776748502653790781841467639710052854677235285180134256316198472826495363223871843264027867035 : Int) * 60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973 * 30751591812252455983787275890285100922996912012399134621860571474332782301165608380545432931243327633334630255568370191048999645335129475918816346112 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2))))) = N3.frac (66772924488767889732787788206478041376803396796182910421776748502653790781841467639710052854677235285180134256316198472826495363223871843264027867035) (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G023082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((66772924488767889732787788206478041376803396796182910421776748502653790781841467639710052854677235285180134256316198472826495363223871843264027867035 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624) * (1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000 : Int) = (1597090394734050551031699189800551983031335075938967738989920197360491974576551725438296906228577775610093589794186108523709634329806269500887025923258083702200176983 : Int) * 2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2))))) + ((q11EdgeS001G023082P01LogK : Rat) * L2.lo)) = N3.frac (1597090394734050551031699189800551983031335075938967738989920197360491974576551725438296906228577775610093589794186108523709634329806269500887025923258083702200176983) (1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (30751591812252455983787275890285100922996912012399134621860571474332782301165608380545432931243327633334630255568370191048999645335129475918816346112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1718319097636129725811167401684922174689194625831609800807930347740174579171796387221689334066630734480122043325712599684419320 : Int) * 30751591812252455983787275890285100922996912012399134621860571474332782301165608380545432931243327633334630255568370191048999645335129475918816346112 + (53501603130009193306865717410173798582230999985715998498199216745990677933887695422146289573607523978388673705361353759765625 : Int) * 60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973) * (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 : Int) = (66772924488767889732796027453360062792572654116664077186758412076651591045610190319088935419079053990275144784910534031519167218974497491743031773285 : Int) * 60934288683127047595817562167014669792270121238273981092145054319801974626153151226419312134952867966186060499591785663568129973 * 30751591812252455983787275890285100922996912012399134621860571474332782301165608380545432931243327633334630255568370191048999645335129475918816346112 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2))))) = N3.frac (66772924488767889732796027453360062792572654116664077186758412076651591045610190319088935419079053990275144784910534031519167218974497491743031773285) (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1130958665416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((66772924488767889732796027453360062792572654116664077186758412076651591045610190319088935419079053990275144784910534031519167218974497491743031773285 : Int) * 1130958665416 + (1 : Int) * 2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624) * (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 : Int) = (66772924490861575949588456064856637639690853290344391461289146254879474011943734368813332305517559884694652836239935341093760345176631706958330677349 : Int) * 2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 * 1130958665416 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2))))) + ((q11EdgeS001G023082P01LogUp - q11EdgeS001G023082P01LogDown) / q11EdgeS001G023082P01LogDown)) = N3.frac (66772924490861575949588456064856637639690853290344391461289146254879474011943734368813332305517559884694652836239935341093760345176631706958330677349) (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G023082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((66772924490861575949588456064856637639690853290344391461289146254879474011943734368813332305517559884694652836239935341093760345176631706958330677349 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624) * (1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000 : Int) = (1597090394735048898419745651381527264977703625753795365495606920212309653963581752225172882755419811042011979711242768853433373019853671345443762276033471437229158057 : Int) * 2367872569543439110751620243551952771070762224954733365883264003523624237189751845301998335705736227766766529678764504710772972690804969645748858650624 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2))))) + ((q11EdgeS001G023082P01LogUp - q11EdgeS001G023082P01LogDown) / q11EdgeS001G023082P01LogDown)) + ((q11EdgeS001G023082P01LogK : Rat) * L2.hi)) = N3.frac (1597090394735048898419745651381527264977703625753795365495606920212309653963581752225172882755419811042011979711242768853433373019853671345443762276033471437229158057) (1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1555252495065 : Int) * 1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000 ≤ (1597090394734050551031699189800551983031335075938967738989920197360491974576551725438296906228577775610093589794186108523709634329806269500887025923258083702200176983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 688090612239033763299391935694196602609600958018515820805387952643446391205995940208183325595109892796530046133544567642711872362584858517195588756573027173618679808 rfl
  have hInt114 : (1597090394734050551031699189800551983031335075938967738989920197360491974576551725438296906228577775610093589794186108523709634329806269500887025923258083702200176983 : Int) * 1099511627776 < ((1555252495065 : Int)+1) * 1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440999014809191215505968974507807244069496324846404492974092029505498576631219409610045556100511706289643263993124603075849763937885956018779323243426972826381320191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2))))) + ((q11EdgeS001G023082P01LogK : Rat) * L2.lo))) = N3.frac (1555252495065) 1099511627776 := root129_rdn_cert (1555252495065 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1555252495067 : Int)-1) * 1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000 < (1597090394735048898419745651381527264977703625753795365495606920212309653963581752225172882755419811042011979711242768853433373019853671345443762276033471437229158057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656695546907691682109209711964422494844170675275767070538941473702768077995668575247607778469144417802390961963748200406638968770276156407360620607833782382055391231 rfl
  have hInt118 : (1597090394735048898419745651381527264977703625753795365495606920212309653963581752225172882755419811042011979711242768853433373019853671345443762276033471437229158057 : Int) * 1099511627776 ≤ (1555252495067 : Int) * 1129089627048224978805360910202003846679097282864920313779479982148944967837215349818228881695621599086173310126669170718561636300470814535974912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472394080140533296696151198237581351834926607589153243240538508446176889841546774570621103226477181283782348162920970311922667530194658128614291392166217617944608768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2))))) + ((q11EdgeS001G023082P01LogUp - q11EdgeS001G023082P01LogDown) / q11EdgeS001G023082P01LogDown)) + ((q11EdgeS001G023082P01LogK : Rat) * L2.hi))) = N3.frac (1555252495067) 1099511627776 := root129_rup_cert (1555252495067 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G023082P01LogPositive.lo = N3.frac (1555252495065) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G023082P01LogPositive.hi = N3.frac (1555252495067) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1555252495065 : Int) * 1099511627776 = (1555252495065 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2))))) + ((q11EdgeS001G023082P01LogK : Rat) * L2.lo))) = q11EdgeS001G023082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1555252495067 : Int) * 1099511627776 = (1555252495067 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P01LogY * q11EdgeS001G023082P01LogP6) / ((1 : Rat) - (q11EdgeS001G023082P01LogY ^ 2))))) + ((q11EdgeS001G023082P01LogUp - q11EdgeS001G023082P01LogDown) / q11EdgeS001G023082P01LogDown)) + ((q11EdgeS001G023082P01LogK : Rat) * L2.hi))) = q11EdgeS001G023082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G023082P01LogValue : QI := ⟨((1555252495065 : Rat) / 1099511627776), ((1555252495067 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P01LogValue_exact : logI q11EdgeS001G023082P01LogArgument = q11EdgeS001G023082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082P01LogArgument q11EdgeS001G023082P01LogK q11EdgeS001G023082P01LogPositive q11EdgeS001G023082P01LogValue q11EdgeS001G023082P01LogK_exact q11EdgeS001G023082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P01LogArgument = N3.frac (100927174978129201021302833121736390103009) (24530207389628373898041409538601006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24530207389628373898041409538601006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24530207389628373898041409538601006249999 rfl
  have hInt7 : (0 : Int) * 24530207389628373898041409538601006250000 < (100927174978129201021302833121736390103009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100927174978129201021302833121736390103008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P01LogPositive.lo = N3.frac (1555252495065) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082P01LogPositive.hi = N3.frac (1555252495067) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G023082P01LogValue.lo = N3.frac (1555252495065) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082P01LogValue.hi = N3.frac (1555252495067) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1555252495065 : Int) * 1099511627776 = (1555252495065 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082P01LogPositive.lo = q11EdgeS001G023082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1555252495067 : Int) * 1099511627776 = (1555252495067 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G023082P01LogPositive.hi = q11EdgeS001G023082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082P01AtanMagnitude : Rat := ((317211283855421743247 : Rat) / 17440652881250000000)
def q11EdgeS001G023082P01AtanReduced : Rat := ((17440652881250000000 : Rat) / 317211283855421743247)
def q11EdgeS001G023082P01AtanRatio : Rat := ((17440652881250000000 : Rat) / 317211283855421743247)
def q11EdgeS001G023082P01AtanDown : Rat := ((30226227147 : Rat) / 549755813888)
def q11EdgeS001G023082P01AtanUp : Rat := ((60452454295 : Rat) / 1099511627776)
def q11EdgeS001G023082P01AtanIndex : Nat := 0
theorem q11EdgeS001G023082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082P01AtanArgument = q11EdgeS001G023082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082P01AtanArgument = N3.frac (317211283855421743247) (17440652881250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17440652881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17440652881249999999 rfl
  have hInt5 : (0 : Int) * 17440652881250000000 ≤ (317211283855421743247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317211283855421743247 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082P01AtanMagnitude = N3.frac (317211283855421743247) (17440652881250000000) := rfl
  have hInt8 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317211283855421743247 : Int) * 17440652881250000000 = (317211283855421743247 : Int) * 17440652881250000000 := rfl
  have hBridge11 : q11EdgeS001G023082P01AtanArgument = q11EdgeS001G023082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082P01AtanMagnitude = q11EdgeS001G023082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G023082P01AtanMagnitude = N3.frac (317211283855421743247) (17440652881250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17440652881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17440652881249999999 rfl
  have hInt5 : (1 : Int) * 17440652881250000000 < (317211283855421743247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299770630974171743246 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17440652881250000000 * (317211283855421743247 : Int) = (17440652881250000000 : Int) * 1 * (317211283855421743247 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082P01AtanMagnitude) = N3.frac (17440652881250000000) (317211283855421743247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082P01AtanReduced = N3.frac (17440652881250000000) (317211283855421743247) := rfl
  have hInt14 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17440652881250000000 : Int) * 317211283855421743247 = (17440652881250000000 : Int) * 317211283855421743247 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082P01AtanMagnitude) = q11EdgeS001G023082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082P01AtanIndex_exact : atIdx q11EdgeS001G023082P01AtanReduced = q11EdgeS001G023082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G023082P01AtanReduced = N3.frac (17440652881250000000) (317211283855421743247) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317211283855421743247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317211283855421743246 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17440652881250000000 : Int) * 8 < (1 : Int) * 317211283855421743247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177686060805421743246 rfl
  have hBridge13 : q11EdgeS001G023082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082P01AtanIndex]
theorem q11EdgeS001G023082P01AtanRatio_exact : (q11EdgeS001G023082P01AtanReduced - (q11EdgeS001G023082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082P01AtanReduced * ((q11EdgeS001G023082P01AtanIndex : Rat) / 4)) = q11EdgeS001G023082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G023082P01AtanReduced = N3.frac (17440652881250000000) (317211283855421743247) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17440652881250000000 : Int) * 1 - (0 : Int) * 317211283855421743247) * (317211283855421743247 : Int) = (17440652881250000000 : Int) * 317211283855421743247 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082P01AtanReduced - ((q11EdgeS001G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (17440652881250000000) (317211283855421743247) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17440652881250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317211283855421743247 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082P01AtanReduced * ((q11EdgeS001G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082P01AtanReduced * ((q11EdgeS001G023082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17440652881250000000 : Int) * 1 * (317211283855421743247 : Int) = (17440652881250000000 : Int) * 317211283855421743247 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P01AtanReduced - ((q11EdgeS001G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P01AtanReduced * ((q11EdgeS001G023082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17440652881250000000) (317211283855421743247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082P01AtanRatio = N3.frac (17440652881250000000) (317211283855421743247) := rfl
  have hInt35 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317211283855421743247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17440652881250000000 : Int) * 317211283855421743247 = (17440652881250000000 : Int) * 317211283855421743247 := rfl
  have hBridge38 : ((q11EdgeS001G023082P01AtanReduced - ((q11EdgeS001G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P01AtanReduced * ((q11EdgeS001G023082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082P01AtanDown_exact : rdn q11EdgeS001G023082P01AtanRatio = q11EdgeS001G023082P01AtanDown := by
  have hBridge1 : q11EdgeS001G023082P01AtanRatio = N3.frac (17440652881250000000) (317211283855421743247) := rfl
  have hInt2 : 0 < (317211283855421743247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60452454294 : Int) * 317211283855421743247 ≤ (17440652881250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128428891866929347382 rfl
  have hInt4 : (17440652881250000000 : Int) * 1099511627776 < ((60452454294 : Int)+1) * 317211283855421743247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188782391988492395864 rfl
  have hBridge5 : (rdn q11EdgeS001G023082P01AtanRatio) = N3.frac (60452454294) 1099511627776 := root129_rdn_cert (60452454294 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60452454294 : Int) * 549755813888 = (30226227147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082P01AtanRatio) = q11EdgeS001G023082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082P01AtanUp_exact : rup q11EdgeS001G023082P01AtanRatio = q11EdgeS001G023082P01AtanUp := by
  have hBridge1 : q11EdgeS001G023082P01AtanRatio = N3.frac (17440652881250000000) (317211283855421743247) := rfl
  have hInt2 : 0 < (317211283855421743247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60452454295 : Int)-1) * 317211283855421743247 < (17440652881250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128428891866929347381 rfl
  have hInt4 : (17440652881250000000 : Int) * 1099511627776 ≤ (60452454295 : Int) * 317211283855421743247 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188782391988492395865 rfl
  have hBridge5 : (rup q11EdgeS001G023082P01AtanRatio) = N3.frac (60452454295) 1099511627776 := root129_rup_cert (60452454295 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P01AtanUp = N3.frac (60452454295) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60452454295 : Int) * 1099511627776 = (60452454295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082P01AtanRatio) = q11EdgeS001G023082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082P01AtanH0 : Rat := ((969888916856249345470495838363734672494295736533575281734760599551919165060759741738339809226152266871443246335997793493 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G023082P01AtanH1 : Rat := ((3206510423697165242290279587894488508768555289820465538807922627545667250402339461263715218408649 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G023082P01AtanH2 : Rat := ((2121158669391179416556166732733062932180522219187470827071517183160376293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G023082P01AtanH3 : Rat := ((1002425805979118244157785047659185833583423212375 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G023082P01AtanH4 : Rat := ((3316323380672351872605503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G023082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P01AtanP1 : Rat := ((913624807542039759609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G023082P01AtanP2 : Rat := ((834710288956229190812005141922982507832881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G023082P01AtanP3 : Rat := ((762612027100995290272377769183240361222397258417013776785903529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G023082P01AtanP4 : Rat := ((696741266489391631427765797105009344797342272967227872671420991447916236519024760161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G023082P01AtanP5 : Rat := ((636560105502967465408187708069027823484419821636274882955697432965292616990725310017055081879787320137049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G023082P01AtanP6 : Rat := ((581577103879089175074342833990339976250667638069243469015907751334861752858121934308342371914986423833490337017675364894653841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G023082P01AtanH6_exact : hsum (-q11EdgeS001G023082P01AtanDown ^ 2) 6 0 = q11EdgeS001G023082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge8 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (-913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082P01AtanH5_exact : hsum (-q11EdgeS001G023082P01AtanDown ^ 2) 5 1 = q11EdgeS001G023082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge8 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (-913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-913624807542039759609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH6)) = q11EdgeS001G023082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P01AtanDown ^ 2) 5 0 q11EdgeS001G023082P01AtanH6 q11EdgeS001G023082P01AtanH5 q11EdgeS001G023082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58c7f31631fb87ea : q11EdgeS001G023082P01AtanH4 = N3.frac (3316323380672351872605503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanH4_exact : hsum (-q11EdgeS001G023082P01AtanDown ^ 2) 4 2 = q11EdgeS001G023082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge8 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (-913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P01AtanH4 = N3.frac (3316323380672351872605503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58c7f31631fb87ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-913624807542039759609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-913624807542039759609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH5) = N3.frac (-913624807542039759609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-913624807542039759609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316323380672351872605503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH5)) = N3.frac (3316323380672351872605503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316323380672351872605503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316323380672351872605503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH5)) = q11EdgeS001G023082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P01AtanDown ^ 2) 4 1 q11EdgeS001G023082P01AtanH5 q11EdgeS001G023082P01AtanH4 q11EdgeS001G023082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d13d6be74c8d242e : q11EdgeS001G023082P01AtanH3 = N3.frac (1002425805979118244157785047659185833583423212375) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanH3_exact : hsum (-q11EdgeS001G023082P01AtanDown ^ 2) 3 3 = q11EdgeS001G023082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge8 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (-913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P01AtanH3 = N3.frac (1002425805979118244157785047659185833583423212375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d13d6be74c8d242e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P01AtanH4 = N3.frac (3316323380672351872605503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58c7f31631fb87ea
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-913624807542039759609 : Int) * (3316323380672351872605503 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-336652812268216015321182119036963204290058703 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH4) = N3.frac (-336652812268216015321182119036963204290058703) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-336652812268216015321182119036963204290058703 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002425805979118244157785047659185833583423212375 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH4)) = N3.frac (1002425805979118244157785047659185833583423212375) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002425805979118244157785047659185833583423212375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002425805979118244157785047659185833583423212375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH4)) = q11EdgeS001G023082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P01AtanDown ^ 2) 3 2 q11EdgeS001G023082P01AtanH4 q11EdgeS001G023082P01AtanH3 q11EdgeS001G023082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f66dc960b8637f0b : q11EdgeS001G023082P01AtanH2 = N3.frac (2121158669391179416556166732733062932180522219187470827071517183160376293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanH2_exact : hsum (-q11EdgeS001G023082P01AtanDown ^ 2) 2 4 = q11EdgeS001G023082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge8 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (-913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P01AtanH2 = N3.frac (2121158669391179416556166732733062932180522219187470827071517183160376293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f66dc960b8637f0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P01AtanH3 = N3.frac (1002425805979118244157785047659185833583423212375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d13d6be74c8d242e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-913624807542039759609 : Int) * (1002425805979118244157785047659185833583423212375 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-915841084062845994747614569652181434883868848201646383708055553961375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH3) = N3.frac (-915841084062845994747614569652181434883868848201646383708055553961375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-915841084062845994747614569652181434883868848201646383708055553961375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121158669391179416556166732733062932180522219187470827071517183160376293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH3)) = N3.frac (2121158669391179416556166732733062932180522219187470827071517183160376293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121158669391179416556166732733062932180522219187470827071517183160376293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121158669391179416556166732733062932180522219187470827071517183160376293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH3)) = q11EdgeS001G023082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P01AtanDown ^ 2) 2 3 q11EdgeS001G023082P01AtanH3 q11EdgeS001G023082P01AtanH2 q11EdgeS001G023082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_92a0954396fe9dfe : q11EdgeS001G023082P01AtanH1 = N3.frac (3206510423697165242290279587894488508768555289820465538807922627545667250402339461263715218408649) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanH1_exact : hsum (-q11EdgeS001G023082P01AtanDown ^ 2) 1 5 = q11EdgeS001G023082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge8 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (-913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P01AtanH1 = N3.frac (3206510423697165242290279587894488508768555289820465538807922627545667250402339461263715218408649) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_92a0954396fe9dfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P01AtanH2 = N3.frac (2121158669391179416556166732733062932180522219187470827071517183160376293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f66dc960b8637f0b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-913624807542039759609 : Int) * (2121158669391179416556166732733062932180522219187470827071517183160376293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1937943181088645437202841633188158694389436084989763665081805156072628024150663639751702549437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH2) = N3.frac (-1937943181088645437202841633188158694389436084989763665081805156072628024150663639751702549437) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1937943181088645437202841633188158694389436084989763665081805156072628024150663639751702549437 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3206510423697165242290279587894488508768555289820465538807922627545667250402339461263715218408649 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH2)) = N3.frac (3206510423697165242290279587894488508768555289820465538807922627545667250402339461263715218408649) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3206510423697165242290279587894488508768555289820465538807922627545667250402339461263715218408649 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3206510423697165242290279587894488508768555289820465538807922627545667250402339461263715218408649 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH2)) = q11EdgeS001G023082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P01AtanDown ^ 2) 1 4 q11EdgeS001G023082P01AtanH2 q11EdgeS001G023082P01AtanH1 q11EdgeS001G023082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3fd0850708fcca10 : q11EdgeS001G023082P01AtanH0 = N3.frac (969888916856249345470495838363734672494295736533575281734760599551919165060759741738339809226152266871443246335997793493) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanH0_exact : hsum (-q11EdgeS001G023082P01AtanDown ^ 2) 0 6 = q11EdgeS001G023082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge8 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (-913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P01AtanH0 = N3.frac (969888916856249345470495838363734672494295736533575281734760599551919165060759741738339809226152266871443246335997793493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3fd0850708fcca10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P01AtanH1 = N3.frac (3206510423697165242290279587894488508768555289820465538807922627545667250402339461263715218408649) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_92a0954396fe9dfe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-913624807542039759609 : Int) * (3206510423697165242290279587894488508768555289820465538807922627545667250402339461263715218408649 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-976515822910622320059709703803971662869039090693324163485349928695419388931527726907711294212054518032067345162152747 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH1) = N3.frac (-976515822910622320059709703803971662869039090693324163485349928695419388931527726907711294212054518032067345162152747) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-976515822910622320059709703803971662869039090693324163485349928695419388931527726907711294212054518032067345162152747 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969888916856249345470495838363734672494295736533575281734760599551919165060759741738339809226152266871443246335997793493 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH1)) = N3.frac (969888916856249345470495838363734672494295736533575281734760599551919165060759741738339809226152266871443246335997793493) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969888916856249345470495838363734672494295736533575281734760599551919165060759741738339809226152266871443246335997793493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969888916856249345470495838363734672494295736533575281734760599551919165060759741738339809226152266871443246335997793493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P01AtanDown ^ 2)) * q11EdgeS001G023082P01AtanH1)) = q11EdgeS001G023082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P01AtanDown ^ 2) 0 5 q11EdgeS001G023082P01AtanH1 q11EdgeS001G023082P01AtanH0 q11EdgeS001G023082P01AtanH1_exact hBridge33
theorem q11EdgeS001G023082P01AtanP0_exact : (q11EdgeS001G023082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G023082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_838c98fe57125146 : q11EdgeS001G023082P01AtanP1 = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanP1_exact : (q11EdgeS001G023082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G023082P01AtanP1 = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_838c98fe57125146
  have hBridge2 : q11EdgeS001G023082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge10 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (913624807542039759609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P01AtanP0 * (q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (913624807542039759609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (913624807542039759609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P01AtanP0 * (q11EdgeS001G023082P01AtanDown ^ 2)) = q11EdgeS001G023082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01AtanDown ^ 2) 0 q11EdgeS001G023082P01AtanP0 q11EdgeS001G023082P01AtanP1 q11EdgeS001G023082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3fa44bef80f710e1 : q11EdgeS001G023082P01AtanP2 = N3.frac (834710288956229190812005141922982507832881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanP2_exact : (q11EdgeS001G023082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G023082P01AtanP2 = N3.frac (834710288956229190812005141922982507832881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3fa44bef80f710e1
  have hBridge2 : q11EdgeS001G023082P01AtanP1 = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_838c98fe57125146
  have hBridge3 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge10 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (913624807542039759609 : Int) * (913624807542039759609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (834710288956229190812005141922982507832881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P01AtanP1 * (q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (834710288956229190812005141922982507832881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (834710288956229190812005141922982507832881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (834710288956229190812005141922982507832881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P01AtanP1 * (q11EdgeS001G023082P01AtanDown ^ 2)) = q11EdgeS001G023082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01AtanDown ^ 2) 1 q11EdgeS001G023082P01AtanP1 q11EdgeS001G023082P01AtanP2 q11EdgeS001G023082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cd88758f66919293 : q11EdgeS001G023082P01AtanP3 = N3.frac (762612027100995290272377769183240361222397258417013776785903529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanP3_exact : (q11EdgeS001G023082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G023082P01AtanP3 = N3.frac (762612027100995290272377769183240361222397258417013776785903529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd88758f66919293
  have hBridge2 : q11EdgeS001G023082P01AtanP2 = N3.frac (834710288956229190812005141922982507832881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3fa44bef80f710e1
  have hBridge3 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge10 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (834710288956229190812005141922982507832881 : Int) * (913624807542039759609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (762612027100995290272377769183240361222397258417013776785903529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P01AtanP2 * (q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (762612027100995290272377769183240361222397258417013776785903529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (762612027100995290272377769183240361222397258417013776785903529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (762612027100995290272377769183240361222397258417013776785903529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P01AtanP2 * (q11EdgeS001G023082P01AtanDown ^ 2)) = q11EdgeS001G023082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01AtanDown ^ 2) 2 q11EdgeS001G023082P01AtanP2 q11EdgeS001G023082P01AtanP3 q11EdgeS001G023082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b2d9a44a0e0d403e : q11EdgeS001G023082P01AtanP4 = N3.frac (696741266489391631427765797105009344797342272967227872671420991447916236519024760161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanP4_exact : (q11EdgeS001G023082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G023082P01AtanP4 = N3.frac (696741266489391631427765797105009344797342272967227872671420991447916236519024760161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b2d9a44a0e0d403e
  have hBridge2 : q11EdgeS001G023082P01AtanP3 = N3.frac (762612027100995290272377769183240361222397258417013776785903529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cd88758f66919293
  have hBridge3 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge10 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (762612027100995290272377769183240361222397258417013776785903529 : Int) * (913624807542039759609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (696741266489391631427765797105009344797342272967227872671420991447916236519024760161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P01AtanP3 * (q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (696741266489391631427765797105009344797342272967227872671420991447916236519024760161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696741266489391631427765797105009344797342272967227872671420991447916236519024760161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (696741266489391631427765797105009344797342272967227872671420991447916236519024760161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P01AtanP3 * (q11EdgeS001G023082P01AtanDown ^ 2)) = q11EdgeS001G023082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01AtanDown ^ 2) 3 q11EdgeS001G023082P01AtanP3 q11EdgeS001G023082P01AtanP4 q11EdgeS001G023082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51070e9fe7342db8 : q11EdgeS001G023082P01AtanP5 = N3.frac (636560105502967465408187708069027823484419821636274882955697432965292616990725310017055081879787320137049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanP5_exact : (q11EdgeS001G023082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G023082P01AtanP5 = N3.frac (636560105502967465408187708069027823484419821636274882955697432965292616990725310017055081879787320137049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51070e9fe7342db8
  have hBridge2 : q11EdgeS001G023082P01AtanP4 = N3.frac (696741266489391631427765797105009344797342272967227872671420991447916236519024760161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b2d9a44a0e0d403e
  have hBridge3 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge10 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (696741266489391631427765797105009344797342272967227872671420991447916236519024760161 : Int) * (913624807542039759609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (636560105502967465408187708069027823484419821636274882955697432965292616990725310017055081879787320137049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P01AtanP4 * (q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (636560105502967465408187708069027823484419821636274882955697432965292616990725310017055081879787320137049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (636560105502967465408187708069027823484419821636274882955697432965292616990725310017055081879787320137049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (636560105502967465408187708069027823484419821636274882955697432965292616990725310017055081879787320137049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P01AtanP4 * (q11EdgeS001G023082P01AtanDown ^ 2)) = q11EdgeS001G023082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01AtanDown ^ 2) 4 q11EdgeS001G023082P01AtanP4 q11EdgeS001G023082P01AtanP5 q11EdgeS001G023082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2e451916270a6886 : q11EdgeS001G023082P01AtanP6 = N3.frac (581577103879089175074342833990339976250667638069243469015907751334861752858121934308342371914986423833490337017675364894653841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanP6_exact : (q11EdgeS001G023082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G023082P01AtanP6 = N3.frac (581577103879089175074342833990339976250667638069243469015907751334861752858121934308342371914986423833490337017675364894653841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2e451916270a6886
  have hBridge2 : q11EdgeS001G023082P01AtanP5 = N3.frac (636560105502967465408187708069027823484419821636274882955697432965292616990725310017055081879787320137049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_51070e9fe7342db8
  have hBridge3 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30226227147 : Int) * (30226227147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (913624807542039759609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P01AtanDown ^ 2) = (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanDown) := pow_two q11EdgeS001G023082P01AtanDown
  have hBridge10 : (q11EdgeS001G023082P01AtanDown ^ 2) = N3.frac (913624807542039759609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (636560105502967465408187708069027823484419821636274882955697432965292616990725310017055081879787320137049 : Int) * (913624807542039759609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (581577103879089175074342833990339976250667638069243469015907751334861752858121934308342371914986423833490337017675364894653841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P01AtanP5 * (q11EdgeS001G023082P01AtanDown ^ 2)) = N3.frac (581577103879089175074342833990339976250667638069243469015907751334861752858121934308342371914986423833490337017675364894653841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581577103879089175074342833990339976250667638069243469015907751334861752858121934308342371914986423833490337017675364894653841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (581577103879089175074342833990339976250667638069243469015907751334861752858121934308342371914986423833490337017675364894653841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P01AtanP5 * (q11EdgeS001G023082P01AtanDown ^ 2)) = q11EdgeS001G023082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P01AtanDown ^ 2) 5 q11EdgeS001G023082P01AtanP5 q11EdgeS001G023082P01AtanP6 q11EdgeS001G023082P01AtanP5_exact hBridge19
def q11EdgeS001G023082P01AtanSeries : QI := ⟨((115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517 : Rat) / (5005 * 2 ^ 507)), ((115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G023082P01AtanShifted : QI := ⟨((115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517 : Rat) / (5005 * 2 ^ 507)), ((115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G023082P01AtanPositive : QI := ⟨((60632301033698676597725246386088710121179237287938373415421126990059292705817457586363692455635234862932096293304490328898879420270273228998325714708827775278431992545969 : Rat) / (95462799072265625 * 2 ^ 507)), ((60632301033735055134249963429255827415398267782069302907821171599257812564755972013736172484710680547121305135213816322810543109147080060809696776361066573820996803099983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G023082P01AtanValue : QI := ⟨((208339647021 : Rat) / 137438953472), ((833358588085 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_38aea40eb89689fe : q11EdgeS001G023082P01AtanSeries.lo = N3.frac (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ac620066628dc3c : q11EdgeS001G023082P01AtanSeries.hi = N3.frac (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanSeries_exact : atser q11EdgeS001G023082P01AtanRatio = q11EdgeS001G023082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082P01AtanRatio q11EdgeS001G023082P01AtanDown q11EdgeS001G023082P01AtanUp q11EdgeS001G023082P01AtanH0 q11EdgeS001G023082P01AtanP6 q11EdgeS001G023082P01AtanSeries
    q11EdgeS001G023082P01AtanDown_exact q11EdgeS001G023082P01AtanUp_exact q11EdgeS001G023082P01AtanH0_exact q11EdgeS001G023082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P01AtanDown = N3.frac (30226227147) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G023082P01AtanUp = N3.frac (60452454295) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P01AtanH0 = N3.frac (969888916856249345470495838363734672494295736533575281734760599551919165060759741738339809226152266871443246335997793493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3fd0850708fcca10
  have hBridge7 : q11EdgeS001G023082P01AtanP6 = N3.frac (581577103879089175074342833990339976250667638069243469015907751334861752858121934308342371914986423833490337017675364894653841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2e451916270a6886
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (30226227147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30226227147 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (30226227147 : Int) * (969888916856249345470495838363734672494295736533575281734760599551919165060759741738339809226152266871443246335997793493 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (29316082708254789862661282797100441018052235994257512857739394087722215102909110010176115712342324711265206611470944789010216554471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanH0) = N3.frac (29316082708254789862661282797100441018052235994257512857739394087722215102909110010176115712342324711265206611470944789010216554471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30226227147 : Int) * (581577103879089175074342833990339976250667638069243469015907751334861752858121934308342371914986423833490337017675364894653841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (17578881645343764229265937111943728525907265438682937608921084248245523801732170050226968870547133020212293432525838133211916724002021627 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanP6) = N3.frac (17578881645343764229265937111943728525907265438682937608921084248245523801732170050226968870547133020212293432525838133211916724002021627) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17578881645343764229265937111943728525907265438682937608921084248245523801732170050226968870547133020212293432525838133211916724002021627 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (17578881645343764229265937111943728525907265438682937608921084248245523801732170050226968870547133020212293432525838133211916724002021627 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanP6) / (13 : Rat)) = N3.frac (17578881645343764229265937111943728525907265438682937608921084248245523801732170050226968870547133020212293432525838133211916724002021627) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((29316082708254789862661282797100441018052235994257512857739394087722215102909110010176115712342324711265206611470944789010216554471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (17578881645343764229265937111943728525907265438682937608921084248245523801732170050226968870547133020212293432525838133211916724002021627 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanH0) - ((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanP6) / (13 : Rat))) = N3.frac (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((29316082708254789862661282797100441018052235994257512857739394087722215102909110010176115712342324711265206611470944789010216554471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (17578881645343764229265937111943728525907265438682937608921084248245523801732170050226968870547133020212293432525838133211916724002021627 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (115183150276893340519815247255444567650773345966868061603440247171351318091876301805458446816887931707048675883182846405959304687137563247241263863981693307 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanH0) + ((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanP6) / (13 : Rat))) = N3.frac (115183150276893340519815247255444567650773345966868061603440247171351318091876301805458446816887931707048675883182846405959304687137563247241263863981693307) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60452454295 : Int) * 549755813888 - (30226227147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G023082P01AtanUp - q11EdgeS001G023082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((115183150276893340519815247255444567650773345966868061603440247171351318091876301805458446816887931707048675883182846405959304687137563247241263863981693307 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanH0) + ((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P01AtanUp - q11EdgeS001G023082P01AtanDown)) = N3.frac (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082P01AtanSeries.lo = N3.frac (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38aea40eb89689fe
  have hBridge52 : q11EdgeS001G023082P01AtanSeries.hi = N3.frac (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ac620066628dc3c
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanH0) - ((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanP6) / (13 : Rat))) = q11EdgeS001G023082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanH0) + ((q11EdgeS001G023082P01AtanDown * q11EdgeS001G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P01AtanUp - q11EdgeS001G023082P01AtanDown)) = q11EdgeS001G023082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_18062ae9540d2dbe : q11EdgeS001G023082P01AtanShifted.lo = N3.frac (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b48d10f90f222185 : q11EdgeS001G023082P01AtanShifted.hi = N3.frac (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanShifted_exact : atanS q11EdgeS001G023082P01AtanReduced = q11EdgeS001G023082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082P01AtanReduced q11EdgeS001G023082P01AtanRatio q11EdgeS001G023082P01AtanIndex q11EdgeS001G023082P01AtanSeries q11EdgeS001G023082P01AtanShifted
    q11EdgeS001G023082P01AtanIndex_exact q11EdgeS001G023082P01AtanRatio_exact q11EdgeS001G023082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P01AtanSeries.lo = N3.frac (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38aea40eb89689fe
  have hBridge5 : q11EdgeS001G023082P01AtanSeries.hi = N3.frac (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ac620066628dc3c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082P01AtanSeries.lo) = N3.frac (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082P01AtanSeries.hi) = N3.frac (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082P01AtanShifted.lo = N3.frac (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18062ae9540d2dbe
  have hBridge17 : q11EdgeS001G023082P01AtanShifted.hi = N3.frac (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b48d10f90f222185
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082P01AtanSeries.lo) = q11EdgeS001G023082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082P01AtanSeries.hi) = q11EdgeS001G023082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8e07ccaaab3a9525 : q11EdgeS001G023082P01AtanPositive.lo = N3.frac (60632301033698676597725246386088710121179237287938373415421126990059292705817457586363692455635234862932096293304490328898879420270273228998325714708827775278431992545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c6950619cf3feae : q11EdgeS001G023082P01AtanPositive.hi = N3.frac (60632301033735055134249963429255827415398267782069302907821171599257812564755972013736172484710680547121305135213816322810543109147080060809696776361066573820996803099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P01AtanPositive_exact : atanP q11EdgeS001G023082P01AtanMagnitude = q11EdgeS001G023082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082P01AtanMagnitude q11EdgeS001G023082P01AtanReduced q11EdgeS001G023082P01AtanShifted q11EdgeS001G023082P01AtanPositive
    q11EdgeS001G023082P01AtanReduced_exact q11EdgeS001G023082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P01AtanMagnitude = N3.frac (317211283855421743247) (17440652881250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17440652881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17440652881249999999 rfl
  have hInt7 : (1 : Int) * 17440652881250000000 < (317211283855421743247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299770630974171743246 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082P01AtanShifted.lo = N3.frac (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18062ae9540d2dbe
  have hBridge24 : q11EdgeS001G023082P01AtanShifted.hi = N3.frac (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b48d10f90f222185
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (115183150278800609989338140458333348673126226504010607221608970390351572069284136955945864654864266185299747332847755315903474627029130278280672783410157947 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60632301033698676597725246386088710121179237287938373415421126990059292705817457586363692455635234862932096293304490328898879420270273228998325714708827775278431992545969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P01AtanShifted.hi) = N3.frac (60632301033698676597725246386088710121179237287938373415421126990059292705817457586363692455635234862932096293304490328898879420270273228998325714708827775278431992545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (115183150276893326984076380340746111116001769770197096654845859385489359222641430656405119483116993032282645561890420842493361642242200674065386382425040517 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60632301033735055134249963429255827415398267782069302907821171599257812564755972013736172484710680547121305135213816322810543109147080060809696776361066573820996803099983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P01AtanShifted.lo) = N3.frac (60632301033735055134249963429255827415398267782069302907821171599257812564755972013736172484710680547121305135213816322810543109147080060809696776361066573820996803099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082P01AtanPositive.lo = N3.frac (60632301033698676597725246386088710121179237287938373415421126990059292705817457586363692455635234862932096293304490328898879420270273228998325714708827775278431992545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e07ccaaab3a9525
  have hBridge46 : q11EdgeS001G023082P01AtanPositive.hi = N3.frac (60632301033735055134249963429255827415398267782069302907821171599257812564755972013736172484710680547121305135213816322810543109147080060809696776361066573820996803099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c6950619cf3feae
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60632301033698676597725246386088710121179237287938373415421126990059292705817457586363692455635234862932096293304490328898879420270273228998325714708827775278431992545969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60632301033698676597725246386088710121179237287938373415421126990059292705817457586363692455635234862932096293304490328898879420270273228998325714708827775278431992545969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P01AtanShifted.hi) = q11EdgeS001G023082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60632301033735055134249963429255827415398267782069302907821171599257812564755972013736172484710680547121305135213816322810543109147080060809696776361066573820996803099983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60632301033735055134249963429255827415398267782069302907821171599257812564755972013736172484710680547121305135213816322810543109147080060809696776361066573820996803099983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P01AtanShifted.lo) = q11EdgeS001G023082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082P01AtanValue_exact : atanI q11EdgeS001G023082P01AtanArgument = q11EdgeS001G023082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082P01AtanArgument q11EdgeS001G023082P01AtanMagnitude q11EdgeS001G023082P01AtanPositive q11EdgeS001G023082P01AtanValue
    q11EdgeS001G023082P01AtanMagnitude_exact q11EdgeS001G023082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P01AtanArgument = N3.frac (317211283855421743247) (17440652881250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17440652881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17440652881249999999 rfl
  have hInt7 : (0 : Int) * 17440652881250000000 ≤ (317211283855421743247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317211283855421743247 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P01AtanPositive.lo = N3.frac (60632301033698676597725246386088710121179237287938373415421126990059292705817457586363692455635234862932096293304490328898879420270273228998325714708827775278431992545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e07ccaaab3a9525
  have hBridge10 : q11EdgeS001G023082P01AtanPositive.hi = N3.frac (60632301033735055134249963429255827415398267782069302907821171599257812564755972013736172484710680547121305135213816322810543109147080060809696776361066573820996803099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c6950619cf3feae
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1666717176168 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60632301033698676597725246386088710121179237287938373415421126990059292705817457586363692455635234862932096293304490328898879420270273228998325714708827775278431992545969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19823921905526468420915777805459359354156706375460809582537341221143735500628155504791307960527868014101021169877962121016476012162097520312113315559091749133473697234944 rfl
  have hInt13 : (60632301033698676597725246386088710121179237287938373415421126990059292705817457586363692455635234862932096293304490328898879420270273228998325714708827775278431992545969 : Int) * 1099511627776 < ((1666717176168 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20174417919962276841330351180434521888138931906876932779190865071144227514521737432686150076804041913975609333194396656818319810621487421660321451493708250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G023082P01AtanPositive.lo) = N3.frac (1666717176168) 1099511627776 := root129_rdn_cert (1666717176168 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1666717176170 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60632301033735055134249963429255827415398267782069302907821171599257812564755972013736172484710680547121305135213816322810543109147080060809696776361066573820996803099983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19824205990438029349156443383852411390340968749781536455687487760203674025054310002108942458746998627359262027648011452392384967416567161934011968704263023354471207927807 rfl
  have hInt17 : (60632301033735055134249963429255827415398267782069302907821171599257812564755972013736172484710680547121305135213816322810543109147080060809696776361066573820996803099983 : Int) * 1099511627776 ≤ (1666717176170 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20174133835050715913089685602041469851954669532556205906040718532084288990095582935368515578584911300717368475424347325442410855367017780038422798348536976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G023082P01AtanPositive.hi) = N3.frac (1666717176170) 1099511627776 := root129_rup_cert (1666717176170 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082P01AtanValue.lo = N3.frac (208339647021) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G023082P01AtanValue.hi = N3.frac (833358588085) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666717176168 : Int) * 137438953472 = (208339647021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082P01AtanPositive.lo) = q11EdgeS001G023082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666717176170 : Int) * 549755813888 = (833358588085 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082P01AtanPositive.hi) = q11EdgeS001G023082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082P01 : EV := ⟨⟨((-58291141645 : Rat) / 137438953472), ((-466329133157 : Rat) / 1099511627776)⟩, ⟨((1555252495065 : Rat) / 2199023255552), ((1555252495067 : Rat) / 2199023255552)⟩, ⟨((208339647021 : Rat) / 137438953472), ((833358588085 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G023082P01AtU_exact : edge q11EdgeS001G023082P01U q11EdgeS001G023082Y = q11EdgeS001G023082P01 := by
  refine q11Edge082_exact q11EdgeS001G023082P01U q11EdgeS001G023082Y q11EdgeS001G023082P01LogArgument q11EdgeS001G023082P01AtanArgument q11EdgeS001G023082P01LogValue q11EdgeS001G023082P01AtanValue q11EdgeS001G023082P01
    q11EdgeS001G023082P01LogArgument_exact q11EdgeS001G023082P01AtanArgument_exact q11EdgeS001G023082P01LogValue_exact q11EdgeS001G023082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P01U = N3.frac (317211283855421743247) (156621222666752202500) := rfl
  have hBridge5 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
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
  have hInt17 : 0 < (156621222666752202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156621222666752202499 rfl
  have hInt18 : (0 : Int) * 156621222666752202500 ≤ (317211283855421743247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317211283855421743247 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082P01LogValue.lo = N3.frac (1555252495065) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082P01LogValue.hi = N3.frac (1555252495067) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1555252495065 : Int) * (2199023255552 : Int) = (1555252495065 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.lo) = N3.frac (1555252495065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1555252495067 : Int) * (2199023255552 : Int) = (1555252495067 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.hi) = N3.frac (1555252495067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082P01AtanValue.lo = N3.frac (208339647021) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G023082P01AtanValue.hi = N3.frac (833358588085) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1555252495065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643770760487 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.lo) - (1 : Rat)) = N3.frac (-643770760487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317211283855421743247 : Int) * (-643770760487 : Int) * (344413710957176123532016353280000 : Int) = (-204211349442662481008236446681289 : Int) * 156621222666752202500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.lo) - (1 : Rat))) = N3.frac (-204211349442662481008236446681289) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269073211685293846509387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (208339647021 : Int) * (269073211685293846509387776 : Int) = (45419743313692645365703125 : Int) * 62648489066700881 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082P01AtanValue.lo) = N3.frac (45419743313692645365703125) (269073211685293846509387776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269073211685293846509387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-204211349442662481008236446681289 : Int) * 269073211685293846509387776 + (45419743313692645365703125 : Int) * 344413710957176123532016353280000) * (344413710957176123532016353280000 : Int) = (-146074078001135894940136446681289 : Int) * 344413710957176123532016353280000 * 269073211685293846509387776 := rfl
  have hBridge57 : ((q11EdgeS001G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P01AtanValue.lo)) = N3.frac (-146074078001135894940136446681289) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1555252495067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-643770760485 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.hi) - (1 : Rat)) = N3.frac (-643770760485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68882742191435224706403270656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317211283855421743247 : Int) * (-643770760485 : Int) * (68882742191435224706403270656000 : Int) = (-40842269888405611688105120638959 : Int) * 156621222666752202500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.hi) - (1 : Rat))) = N3.frac (-40842269888405611688105120638959) (68882742191435224706403270656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (833358588085 : Int) * (1076292846741175386037551104 : Int) = (181678973254988589623828125 : Int) * 62648489066700881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082P01AtanValue.hi) = N3.frac (181678973254988589623828125) (1076292846741175386037551104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68882742191435224706403270656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68882742191435224706403270656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-40842269888405611688105120638959 : Int) * 1076292846741175386037551104 + (181678973254988589623828125 : Int) * 68882742191435224706403270656000) * (68882742191435224706403270656000 : Int) = (-29214815600086341952180120638959 : Int) * 68882742191435224706403270656000 * 1076292846741175386037551104 := rfl
  have hBridge77 : ((q11EdgeS001G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P01AtanValue.hi)) = N3.frac (-29214815600086341952180120638959) (68882742191435224706403270656000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344413710957176123532016353280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-466329133160 : Int) * 344413710957176123532016353280000 ≤ (-146074078001135894940136446681289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171415345522316965918021292916736 rfl
  have hInt80 : (-146074078001135894940136446681289 : Int) * 1099511627776 < ((-466329133160 : Int)+1) * 344413710957176123532016353280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172998365434859157613995060363263 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P01AtanValue.lo))) = N3.frac (-466329133160) 1099511627776 := root129_rdn_cert (-466329133160 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68882742191435224706403270656000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-466329133157 : Int)-1) * 68882742191435224706403270656000 < (-29214815600086341952180120638959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51369543257060261298674719522815 rfl
  have hInt84 : (-29214815600086341952180120638959 : Int) * 1099511627776 ≤ (-466329133157 : Int) * 68882742191435224706403270656000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17513198934374963407728551133184 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P01AtanValue.hi))) = N3.frac (-466329133157) 1099511627776 := root129_rup_cert (-466329133157 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082P01.g.lo = N3.frac (-58291141645) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-466329133160 : Int) * 137438953472 = (-58291141645 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P01AtanValue.lo))) = q11EdgeS001G023082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082P01.g.hi = N3.frac (-466329133157) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-466329133157 : Int) * 1099511627776 = (-466329133157 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P01AtanValue.hi))) = q11EdgeS001G023082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082P01.l.lo = N3.frac (1555252495065) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1555252495065 : Int) * 2199023255552 = (1555252495065 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.lo) = q11EdgeS001G023082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082P01.l.hi = N3.frac (1555252495067) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1555252495067 : Int) * 2199023255552 = (1555252495067 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P01LogValue.hi) = q11EdgeS001G023082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082P01.a.lo = N3.frac (208339647021) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (208339647021 : Int) * 137438953472 = (208339647021 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G023082P01AtanValue.lo = q11EdgeS001G023082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082P01.a.hi = N3.frac (833358588085) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (833358588085 : Int) * 549755813888 = (833358588085 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G023082P01AtanValue.hi = q11EdgeS001G023082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082P01_exact : edge (q11EdgeS001G023082X - pinnedEdge 1) q11EdgeS001G023082Y = q11EdgeS001G023082P01 := by
  rw [q11EdgeS001G023082P01U_exact]
  exact q11EdgeS001G023082P01AtU_exact

end Li2Lean.P0.Q11Data
end
