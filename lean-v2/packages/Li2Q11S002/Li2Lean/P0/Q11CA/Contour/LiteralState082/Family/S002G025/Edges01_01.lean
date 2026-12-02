/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G025.Coordinates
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
def q11EdgeS002G025082P01U : Rat := ((5069865282419190535063 : Rat) / 2516440817937565622500)
def q11EdgeS002G025082P01LogArgument : Rat := ((25919077215245388307074160470218404232413969 : Rat) / 6332474390182284292029056461493812506250000)
def q11EdgeS002G025082P01AtanArgument : Rat := ((5069865282419190535063 : Rat) / 464266338825000000000)
theorem q11EdgeS002G025082P01U_exact : q11EdgeS002G025082X - pinnedEdge 1 = q11EdgeS002G025082P01U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 32 - (12 : Int) * 5032881635875131245000) * (2516440817937565622500 : Int) = (5069865282419190535063 : Int) * 5032881635875131245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G025082X - pinnedEdge 1) = N3.frac (5069865282419190535063) (2516440817937565622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082P01U = N3.frac (5069865282419190535063) (2516440817937565622500) := rfl
  have hInt9 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5069865282419190535063 : Int) * 2516440817937565622500 = (5069865282419190535063 : Int) * 2516440817937565622500 := rfl
  have hBridge12 : (q11EdgeS002G025082X - pinnedEdge 1) = q11EdgeS002G025082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082P01LogArgument_exact : q11EdgeS002G025082P01U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082P01LogArgument := by
  have hBridge1 : q11EdgeS002G025082P01U = N3.frac (5069865282419190535063) (2516440817937565622500) := rfl
  have hInt2 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5069865282419190535063 : Int) * (5069865282419190535063 : Int) * (6332474390182284292029056461493812506250000 : Int) = (25703533981879418604693535470218404232413969 : Int) * 2516440817937565622500 * 2516440817937565622500 := rfl
  have hBridge6 : (q11EdgeS002G025082P01U * q11EdgeS002G025082P01U) = N3.frac (25703533981879418604693535470218404232413969) (6332474390182284292029056461493812506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01U ^ 2) = (q11EdgeS002G025082P01U * q11EdgeS002G025082P01U) := pow_two q11EdgeS002G025082P01U
  have hBridge8 : (q11EdgeS002G025082P01U ^ 2) = N3.frac (25703533981879418604693535470218404232413969) (6332474390182284292029056461493812506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt10 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810945570000000 : Int) * (810945570000000 : Int) * (19320682336896044826083580287161 : Int) = (657632717502624900000000000000 : Int) * 4395529812991381 * 4395529812991381 := rfl
  have hBridge14 : (q11EdgeS002G025082Y * q11EdgeS002G025082Y) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G025082Y ^ 2) = (q11EdgeS002G025082Y * q11EdgeS002G025082Y) := pow_two q11EdgeS002G025082Y
  have hBridge16 : (q11EdgeS002G025082Y ^ 2) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := hBridge15.trans hBridge14
  have hInt17 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25703533981879418604693535470218404232413969 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 6332474390182284292029056461493812506250000) * (6332474390182284292029056461493812506250000 : Int) = (25919077215245388307074160470218404232413969 : Int) * 6332474390182284292029056461493812506250000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082P01U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (25919077215245388307074160470218404232413969) (6332474390182284292029056461493812506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082P01LogArgument = N3.frac (25919077215245388307074160470218404232413969) (6332474390182284292029056461493812506250000) := rfl
  have hInt23 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25919077215245388307074160470218404232413969 : Int) * 6332474390182284292029056461493812506250000 = (25919077215245388307074160470218404232413969 : Int) * 6332474390182284292029056461493812506250000 := rfl
  have hBridge26 : ((q11EdgeS002G025082P01U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082P01AtanArgument_exact : q11EdgeS002G025082P01U / q11EdgeS002G025082Y = q11EdgeS002G025082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G025082P01U = N3.frac (5069865282419190535063) (2516440817937565622500) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5069865282419190535063 : Int) * 4395529812991381 * (464266338825000000000 : Int) = (5069865282419190535063 : Int) * 2516440817937565622500 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082P01U / q11EdgeS002G025082Y) = N3.frac (5069865282419190535063) (464266338825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082P01AtanArgument = N3.frac (5069865282419190535063) (464266338825000000000) := rfl
  have hInt10 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5069865282419190535063 : Int) * 464266338825000000000 = (5069865282419190535063 : Int) * 464266338825000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082P01U / q11EdgeS002G025082Y) = q11EdgeS002G025082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082P01LogK : Int := 2
def q11EdgeS002G025082P01LogDown : Rat := ((562543269491 : Rat) / 549755813888)
def q11EdgeS002G025082P01LogUp : Rat := ((1125086538983 : Rat) / 1099511627776)
def q11EdgeS002G025082P01LogY : Rat := ((12787455603 : Rat) / 1112299083379)
theorem q11EdgeS002G025082P01LogK_exact : logRed q11EdgeS002G025082P01LogArgument = q11EdgeS002G025082P01LogK := by
  have hBridge1 : q11EdgeS002G025082P01LogArgument = N3.frac (25919077215245388307074160470218404232413969) (6332474390182284292029056461493812506250000) := rfl
  have hInt2 : (6332474390182284292029056461493812506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2240443249874589995004166401541541690142129 : Int) * 25919077215245388307074160470218404232413969 + (-9170226046220650812703904864144417254122620 : Int) * 6332474390182284292029056461493812506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082P01LogArgument.num = (25919077215245388307074160470218404232413969 : Int) ∧ q11EdgeS002G025082P01LogArgument.den = (6332474390182284292029056461493812506250000 : Nat) := N3.canonical hInt2 (2240443249874589995004166401541541690142129) (-9170226046220650812703904864144417254122620) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25919077215245388307074160470218404232413969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25919077215245388307074160470218404232413969 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25919077215245388307074160470218404232413969 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6332474390182284292029056461493812506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6332474390182284292029056461493812506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6332474390182284292029056461493812506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25919077215245388307074160470218404232413969 : Int) * 1 * (25329897560729137168116225845975250025000000 : Int) = (25919077215245388307074160470218404232413969 : Int) * 6332474390182284292029056461493812506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082P01LogArgument / pow2z (2 : Int)) = N3.frac (25919077215245388307074160470218404232413969) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25919077215245388307074160470218404232413969 : Int) * 3 ≤ (4 : Int) * 25329897560729137168116225845975250025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23562358597180383751242421973245787402758093 rfl
  have hBridge42 : (q11EdgeS002G025082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt45 : (2 : Int) * 25329897560729137168116225845975250025000000 ≤ (25919077215245388307074160470218404232413969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27097436524277890584990029718704712647241907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G025082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G025082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25919077215245388307074160470218404232413969 : Int) - (Nat.log2 6332474390182284292029056461493812506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G025082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G025082P01LogDown_exact : rdn (q11EdgeS002G025082P01LogArgument / pow2z q11EdgeS002G025082P01LogK) = q11EdgeS002G025082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G025082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P01LogArgument = N3.frac (25919077215245388307074160470218404232413969) (6332474390182284292029056461493812506250000) := rfl
  have hInt10 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25919077215245388307074160470218404232413969 : Int) * 1 * (25329897560729137168116225845975250025000000 : Int) = (25919077215245388307074160470218404232413969 : Int) * 6332474390182284292029056461493812506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P01LogArgument / pow2z q11EdgeS002G025082P01LogK) = N3.frac (25919077215245388307074160470218404232413969) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25329897560729137168116225845975250025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1125086538982 : Int) * 25329897560729137168116225845975250025000000 ≤ (25919077215245388307074160470218404232413969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16940923949285896793922142755291902520802944 rfl
  have hInt18 : (25919077215245388307074160470218404232413969 : Int) * 1099511627776 < ((1125086538982 : Int)+1) * 25329897560729137168116225845975250025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8388973611443240374194083090683347504197055 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082P01LogArgument / pow2z q11EdgeS002G025082P01LogK)) = N3.frac (1125086538982) 1099511627776 := root129_rdn_cert (1125086538982 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P01LogDown = N3.frac (562543269491) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125086538982 : Int) * 549755813888 = (562543269491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082P01LogArgument / pow2z q11EdgeS002G025082P01LogK)) = q11EdgeS002G025082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P01LogUp_exact : rup (q11EdgeS002G025082P01LogArgument / pow2z q11EdgeS002G025082P01LogK) = q11EdgeS002G025082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G025082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P01LogArgument = N3.frac (25919077215245388307074160470218404232413969) (6332474390182284292029056461493812506250000) := rfl
  have hInt10 : (6332474390182284292029056461493812506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25919077215245388307074160470218404232413969 : Int) * 1 * (25329897560729137168116225845975250025000000 : Int) = (25919077215245388307074160470218404232413969 : Int) * 6332474390182284292029056461493812506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P01LogArgument / pow2z q11EdgeS002G025082P01LogK) = N3.frac (25919077215245388307074160470218404232413969) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25329897560729137168116225845975250025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1125086538983 : Int)-1) * 25329897560729137168116225845975250025000000 < (25919077215245388307074160470218404232413969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16940923949285896793922142755291902520802943 rfl
  have hInt18 : (25919077215245388307074160470218404232413969 : Int) * 1099511627776 ≤ (1125086538983 : Int) * 25329897560729137168116225845975250025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8388973611443240374194083090683347504197056 rfl
  have hBridge19 : (rup (q11EdgeS002G025082P01LogArgument / pow2z q11EdgeS002G025082P01LogK)) = N3.frac (1125086538983) 1099511627776 := root129_rup_cert (1125086538983 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P01LogUp = N3.frac (1125086538983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125086538983 : Int) * 1099511627776 = (1125086538983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082P01LogArgument / pow2z q11EdgeS002G025082P01LogK)) = q11EdgeS002G025082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P01LogY_exact : logCoordinate q11EdgeS002G025082P01LogDown = q11EdgeS002G025082P01LogY := by
  have hBridge1 : q11EdgeS002G025082P01LogDown = N3.frac (562543269491) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((562543269491 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (12787455603 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082P01LogDown - (1 : Rat)) = N3.frac (12787455603) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((562543269491 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1112299083379 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082P01LogDown + (1 : Rat)) = N3.frac (1112299083379) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12787455603 : Int) * 549755813888 * (1112299083379 : Int) = (12787455603 : Int) * 549755813888 * (1112299083379 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082P01LogDown - (1 : Rat)) / (q11EdgeS002G025082P01LogDown + (1 : Rat))) = N3.frac (12787455603) (1112299083379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082P01LogDown = ((q11EdgeS002G025082P01LogDown - (1 : Rat)) / (q11EdgeS002G025082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082P01LogDown = N3.frac (12787455603) (1112299083379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt23 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12787455603 : Int) * 1112299083379 = (12787455603 : Int) * 1112299083379 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082P01LogDown = q11EdgeS002G025082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082P01LogH0 : Rat := ((1116080851695918013496619105799427773792615682321754983901120095446007983335670974253093175701859496309987085744027037008492 : Rat) / 1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385)
def q11EdgeS002G025082P01LogH1 : Rat := ((902127259037328838826720192788932409637679217747598589694182975415783861222599249249326000265432769 : Rat) / 2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955)
def q11EdgeS002G025082P01LogH2 : Rat := ((145834811019935978269494751207837074774401580908157992665531221318465956192 : Rat) / 729105216514526506590642683323288224047604335795923545640732543642814902585)
def q11EdgeS002G025082P01LogH3 : Rat := ((16839285073295565653667671836827501024522279199015 : Rat) / 117862878246753048990141645801363526467805947335837)
def q11EdgeS002G025082P01LogH4 : Rat := ((13610773430930587799476532 : Rat) / 122483715837690595811706459)
def q11EdgeS002G025082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P01LogP1 : Rat := ((163519020798696093609 : Rat) / 1237209250885763594057641)
def q11EdgeS002G025082P01LogP2 : Rat := ((26738470162964405647459336306276490644881 : Rat) / 1530686730477312324547294101316409434646830484881)
def q11EdgeS002G025082P01LogP3 : Rat := ((4372248458703091574595488580590981922788929402959887952665529 : Rat) / 1893779783154614302832838138502047335188582690379022196469435178293025721)
def q11EdgeS002G025082P01LogP4 : Rat := ((714945786655737769502241588120245938524946841166239546105016839775878711251504161 : Rat) / 2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161)
def q11EdgeS002G025082P01LogP5 : Rat := ((116907234958099724390143708899985470827200325483822149298196885970058907708865511674603868916109007049 : Rat) / 2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201)
def q11EdgeS002G025082P01LogP6 : Rat := ((19116556584631559870210171602758222364447628593337153533556926131856015622478601903514123965021701081639736842056144849841 : Rat) / 3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841)
theorem q11EdgeS002G025082P01LogH6_exact : hsum (q11EdgeS002G025082P01LogY ^ 2) 6 0 = q11EdgeS002G025082P01LogH6 := by
  have hBridge1 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt2 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge6 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge8 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082P01LogH5_exact : hsum (q11EdgeS002G025082P01LogY ^ 2) 5 1 = q11EdgeS002G025082P01LogH5 := by
  have hBridge1 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt2 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge6 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge8 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163519020798696093609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1237209250885763594057641 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH6)) = q11EdgeS002G025082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 5 0 q11EdgeS002G025082P01LogH6 q11EdgeS002G025082P01LogH5 q11EdgeS002G025082P01LogH6_exact hBridge32
theorem q11EdgeS002G025082P01LogH4_exact : hsum (q11EdgeS002G025082P01LogY ^ 2) 4 2 = q11EdgeS002G025082P01LogH4 := by
  have hBridge1 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt2 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge6 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge8 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P01LogH4 = N3.frac (13610773430930587799476532) (122483715837690595811706459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13609301759743399534634051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163519020798696093609 : Int) * (1 : Int) * (13609301759743399534634051 : Int) = (163519020798696093609 : Int) * 1237209250885763594057641 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH5) = N3.frac (163519020798696093609) (13609301759743399534634051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13609301759743399534634051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122483715837690595811706459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13609301759743399534634051 + (163519020798696093609 : Int) * 9) * (122483715837690595811706459 : Int) = (13610773430930587799476532 : Int) * 9 * 13609301759743399534634051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH5)) = N3.frac (13610773430930587799476532) (122483715837690595811706459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122483715837690595811706459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122483715837690595811706459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13610773430930587799476532 : Int) * 122483715837690595811706459 = (13610773430930587799476532 : Int) * 122483715837690595811706459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH5)) = q11EdgeS002G025082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 4 1 q11EdgeS002G025082P01LogH5 q11EdgeS002G025082P01LogH4 q11EdgeS002G025082P01LogH5_exact hBridge32
theorem q11EdgeS002G025082P01LogH3_exact : hsum (q11EdgeS002G025082P01LogY ^ 2) 3 3 = q11EdgeS002G025082P01LogH3 := by
  have hBridge1 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt2 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge6 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge8 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P01LogH3 = N3.frac (16839285073295565653667671836827501024522279199015) (117862878246753048990141645801363526467805947335837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P01LogH4 = N3.frac (13610773430930587799476532) (122483715837690595811706459) := rfl
  have hInt19 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122483715837690595811706459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16837554035250435570020235114480503781115135333691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163519020798696093609 : Int) * (13610773430930587799476532 : Int) * (16837554035250435570020235114480503781115135333691 : Int) = (247291149304297663919531763856749058163409332 : Int) * 1237209250885763594057641 * 122483715837690595811706459 := rfl
  have hBridge23 : ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH4) = N3.frac (247291149304297663919531763856749058163409332) (16837554035250435570020235114480503781115135333691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16837554035250435570020235114480503781115135333691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117862878246753048990141645801363526467805947335837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16837554035250435570020235114480503781115135333691 + (247291149304297663919531763856749058163409332 : Int) * 7) * (117862878246753048990141645801363526467805947335837 : Int) = (16839285073295565653667671836827501024522279199015 : Int) * 7 * 16837554035250435570020235114480503781115135333691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH4)) = N3.frac (16839285073295565653667671836827501024522279199015) (117862878246753048990141645801363526467805947335837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117862878246753048990141645801363526467805947335837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117862878246753048990141645801363526467805947335837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16839285073295565653667671836827501024522279199015 : Int) * 117862878246753048990141645801363526467805947335837 = (16839285073295565653667671836827501024522279199015 : Int) * 117862878246753048990141645801363526467805947335837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH4)) = q11EdgeS002G025082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 3 2 q11EdgeS002G025082P01LogH4 q11EdgeS002G025082P01LogH3 q11EdgeS002G025082P01LogH4_exact hBridge32
theorem q11EdgeS002G025082P01LogH2_exact : hsum (q11EdgeS002G025082P01LogY ^ 2) 2 4 = q11EdgeS002G025082P01LogH2 := by
  have hBridge1 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt2 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge6 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge8 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P01LogH2 = N3.frac (145834811019935978269494751207837074774401580908157992665531221318465956192) (729105216514526506590642683323288224047604335795923545640732543642814902585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P01LogH3 = N3.frac (16839285073295565653667671836827501024522279199015) (117862878246753048990141645801363526467805947335837) := rfl
  have hInt19 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117862878246753048990141645801363526467805947335837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145821043302905301318128536664657644809520867159184709128146508728562980517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163519020798696093609 : Int) * (16839285073295565653667671836827501024522279199015 : Int) * (145821043302905301318128536664657644809520867159184709128146508728562980517 : Int) = (2753543406135390273242908635885992976142749794656707476942517980595135 : Int) * 1237209250885763594057641 * 117862878246753048990141645801363526467805947335837 := rfl
  have hBridge23 : ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH3) = N3.frac (2753543406135390273242908635885992976142749794656707476942517980595135) (145821043302905301318128536664657644809520867159184709128146508728562980517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145821043302905301318128536664657644809520867159184709128146508728562980517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (729105216514526506590642683323288224047604335795923545640732543642814902585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145821043302905301318128536664657644809520867159184709128146508728562980517 + (2753543406135390273242908635885992976142749794656707476942517980595135 : Int) * 5) * (729105216514526506590642683323288224047604335795923545640732543642814902585 : Int) = (145834811019935978269494751207837074774401580908157992665531221318465956192 : Int) * 5 * 145821043302905301318128536664657644809520867159184709128146508728562980517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH3)) = N3.frac (145834811019935978269494751207837074774401580908157992665531221318465956192) (729105216514526506590642683323288224047604335795923545640732543642814902585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (729105216514526506590642683323288224047604335795923545640732543642814902585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (729105216514526506590642683323288224047604335795923545640732543642814902585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145834811019935978269494751207837074774401580908157992665531221318465956192 : Int) * 729105216514526506590642683323288224047604335795923545640732543642814902585 = (145834811019935978269494751207837074774401580908157992665531221318465956192 : Int) * 729105216514526506590642683323288224047604335795923545640732543642814902585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH3)) = q11EdgeS002G025082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 2 3 q11EdgeS002G025082P01LogH3 q11EdgeS002G025082P01LogH2 q11EdgeS002G025082P01LogH3_exact hBridge32
theorem q11EdgeS002G025082P01LogH1_exact : hsum (q11EdgeS002G025082P01LogY ^ 2) 1 5 = q11EdgeS002G025082P01LogH1 := by
  have hBridge1 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt2 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge6 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge8 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P01LogH1 = N3.frac (902127259037328838826720192788932409637679217747598589694182975415783861222599249249326000265432769) (2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P01LogH2 = N3.frac (145834811019935978269494751207837074774401580908157992665531221318465956192) (729105216514526506590642683323288224047604335795923545640732543642814902585) := rfl
  have hInt19 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (729105216514526506590642683323288224047604335795923545640732543642814902585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902055718740839810350210596723499103524399400726543623046419531626490413260109956188564984289901985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163519020798696093609 : Int) * (145834811019935978269494751207837074774401580908157992665531221318465956192 : Int) * (902055718740839810350210596723499103524399400726543623046419531626490413260109956188564984289901985 : Int) = (23846765496342825503198688477768704426605673684988882587814596431149320829764353587005325176928 : Int) * 1237209250885763594057641 * 729105216514526506590642683323288224047604335795923545640732543642814902585 := rfl
  have hBridge23 : ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH2) = N3.frac (23846765496342825503198688477768704426605673684988882587814596431149320829764353587005325176928) (902055718740839810350210596723499103524399400726543623046419531626490413260109956188564984289901985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (902055718740839810350210596723499103524399400726543623046419531626490413260109956188564984289901985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 902055718740839810350210596723499103524399400726543623046419531626490413260109956188564984289901985 + (23846765496342825503198688477768704426605673684988882587814596431149320829764353587005325176928 : Int) * 3) * (2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955 : Int) = (902127259037328838826720192788932409637679217747598589694182975415783861222599249249326000265432769 : Int) * 3 * 902055718740839810350210596723499103524399400726543623046419531626490413260109956188564984289901985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH2)) = N3.frac (902127259037328838826720192788932409637679217747598589694182975415783861222599249249326000265432769) (2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (902127259037328838826720192788932409637679217747598589694182975415783861222599249249326000265432769 : Int) * 2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955 = (902127259037328838826720192788932409637679217747598589694182975415783861222599249249326000265432769 : Int) * 2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH2)) = q11EdgeS002G025082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 1 4 q11EdgeS002G025082P01LogH2 q11EdgeS002G025082P01LogH1 q11EdgeS002G025082P01LogH2_exact hBridge32
theorem q11EdgeS002G025082P01LogH0_exact : hsum (q11EdgeS002G025082P01LogY ^ 2) 0 6 = q11EdgeS002G025082P01LogH0 := by
  have hBridge1 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt2 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge6 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge8 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P01LogH0 = N3.frac (1116080851695918013496619105799427773792615682321754983901120095446007983335670974253093175701859496309987085744027037008492) (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P01LogH1 = N3.frac (902127259037328838826720192788932409637679217747598589694182975415783861222599249249326000265432769) (2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955) := rfl
  have hInt19 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163519020798696093609 : Int) * (902127259037328838826720192788932409637679217747598589694182975415783861222599249249326000265432769 : Int) * (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 : Int) = (49171655344531890957997407073306226433463849129201234337274932390004872644798161203047372796218702783641343238706691107 : Int) * 1237209250885763594057641 * 2706167156222519431050631790170497310573198202179630869139258594879471239780329868565694952869705955 := rfl
  have hBridge23 : ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH1) = N3.frac (49171655344531890957997407073306226433463849129201234337274932390004872644798161203047372796218702783641343238706691107) (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 + (49171655344531890957997407073306226433463849129201234337274932390004872644798161203047372796218702783641343238706691107 : Int) * 1) * (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 : Int) = (1116080851695918013496619105799427773792615682321754983901120095446007983335670974253093175701859496309987085744027037008492 : Int) * 1 * 1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH1)) = N3.frac (1116080851695918013496619105799427773792615682321754983901120095446007983335670974253093175701859496309987085744027037008492) (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1116080851695918013496619105799427773792615682321754983901120095446007983335670974253093175701859496309987085744027037008492 : Int) * 1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 = (1116080851695918013496619105799427773792615682321754983901120095446007983335670974253093175701859496309987085744027037008492 : Int) * 1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P01LogY ^ 2) * q11EdgeS002G025082P01LogH1)) = q11EdgeS002G025082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 0 5 q11EdgeS002G025082P01LogH1 q11EdgeS002G025082P01LogH0 q11EdgeS002G025082P01LogH1_exact hBridge32
theorem q11EdgeS002G025082P01LogP0_exact : (q11EdgeS002G025082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P01LogP0 := by
  have hBridge1 : q11EdgeS002G025082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082P01LogP1_exact : (q11EdgeS002G025082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P01LogP1 := by
  have hBridge1 : q11EdgeS002G025082P01LogP1 = N3.frac (163519020798696093609) (1237209250885763594057641) := rfl
  have hBridge2 : q11EdgeS002G025082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt4 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge8 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge10 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (163519020798696093609 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1 * 1237209250885763594057641 := rfl
  have hBridge15 : (q11EdgeS002G025082P01LogP0 * (q11EdgeS002G025082P01LogY ^ 2)) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163519020798696093609 : Int) * 1237209250885763594057641 = (163519020798696093609 : Int) * 1237209250885763594057641 := rfl
  have hBridge19 : (q11EdgeS002G025082P01LogP0 * (q11EdgeS002G025082P01LogY ^ 2)) = q11EdgeS002G025082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 0 q11EdgeS002G025082P01LogP0 q11EdgeS002G025082P01LogP1 q11EdgeS002G025082P01LogP0_exact hBridge19
theorem q11EdgeS002G025082P01LogP2_exact : (q11EdgeS002G025082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P01LogP2 := by
  have hBridge1 : q11EdgeS002G025082P01LogP2 = N3.frac (26738470162964405647459336306276490644881) (1530686730477312324547294101316409434646830484881) := rfl
  have hBridge2 : q11EdgeS002G025082P01LogP1 = N3.frac (163519020798696093609) (1237209250885763594057641) := rfl
  have hBridge3 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt4 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge8 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge10 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge9.trans hBridge8
  have hInt11 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1530686730477312324547294101316409434646830484881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163519020798696093609 : Int) * (163519020798696093609 : Int) * (1530686730477312324547294101316409434646830484881 : Int) = (26738470162964405647459336306276490644881 : Int) * 1237209250885763594057641 * 1237209250885763594057641 := rfl
  have hBridge15 : (q11EdgeS002G025082P01LogP1 * (q11EdgeS002G025082P01LogY ^ 2)) = N3.frac (26738470162964405647459336306276490644881) (1530686730477312324547294101316409434646830484881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1530686730477312324547294101316409434646830484881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1530686730477312324547294101316409434646830484881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26738470162964405647459336306276490644881 : Int) * 1530686730477312324547294101316409434646830484881 = (26738470162964405647459336306276490644881 : Int) * 1530686730477312324547294101316409434646830484881 := rfl
  have hBridge19 : (q11EdgeS002G025082P01LogP1 * (q11EdgeS002G025082P01LogY ^ 2)) = q11EdgeS002G025082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 1 q11EdgeS002G025082P01LogP1 q11EdgeS002G025082P01LogP2 q11EdgeS002G025082P01LogP1_exact hBridge19
theorem q11EdgeS002G025082P01LogP3_exact : (q11EdgeS002G025082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P01LogP3 := by
  have hBridge1 : q11EdgeS002G025082P01LogP3 = N3.frac (4372248458703091574595488580590981922788929402959887952665529) (1893779783154614302832838138502047335188582690379022196469435178293025721) := rfl
  have hBridge2 : q11EdgeS002G025082P01LogP2 = N3.frac (26738470162964405647459336306276490644881) (1530686730477312324547294101316409434646830484881) := rfl
  have hBridge3 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt4 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge8 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge10 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge9.trans hBridge8
  have hInt11 : (1530686730477312324547294101316409434646830484881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1893779783154614302832838138502047335188582690379022196469435178293025721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26738470162964405647459336306276490644881 : Int) * (163519020798696093609 : Int) * (1893779783154614302832838138502047335188582690379022196469435178293025721 : Int) = (4372248458703091574595488580590981922788929402959887952665529 : Int) * 1530686730477312324547294101316409434646830484881 * 1237209250885763594057641 := rfl
  have hBridge15 : (q11EdgeS002G025082P01LogP2 * (q11EdgeS002G025082P01LogY ^ 2)) = N3.frac (4372248458703091574595488580590981922788929402959887952665529) (1893779783154614302832838138502047335188582690379022196469435178293025721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1893779783154614302832838138502047335188582690379022196469435178293025721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893779783154614302832838138502047335188582690379022196469435178293025721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4372248458703091574595488580590981922788929402959887952665529 : Int) * 1893779783154614302832838138502047335188582690379022196469435178293025721 = (4372248458703091574595488580590981922788929402959887952665529 : Int) * 1893779783154614302832838138502047335188582690379022196469435178293025721 := rfl
  have hBridge19 : (q11EdgeS002G025082P01LogP2 * (q11EdgeS002G025082P01LogY ^ 2)) = q11EdgeS002G025082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 2 q11EdgeS002G025082P01LogP2 q11EdgeS002G025082P01LogP3 q11EdgeS002G025082P01LogP2_exact hBridge19
theorem q11EdgeS002G025082P01LogP4_exact : (q11EdgeS002G025082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P01LogP4 := by
  have hBridge1 : q11EdgeS002G025082P01LogP4 = N3.frac (714945786655737769502241588120245938524946841166239546105016839775878711251504161) (2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161) := rfl
  have hBridge2 : q11EdgeS002G025082P01LogP3 = N3.frac (4372248458703091574595488580590981922788929402959887952665529) (1893779783154614302832838138502047335188582690379022196469435178293025721) := rfl
  have hBridge3 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt4 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge8 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge10 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge9.trans hBridge8
  have hInt11 : (1893779783154614302832838138502047335188582690379022196469435178293025721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4372248458703091574595488580590981922788929402959887952665529 : Int) * (163519020798696093609 : Int) * (2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161 : Int) = (714945786655737769502241588120245938524946841166239546105016839775878711251504161 : Int) * 1893779783154614302832838138502047335188582690379022196469435178293025721 * 1237209250885763594057641 := rfl
  have hBridge15 : (q11EdgeS002G025082P01LogP3 * (q11EdgeS002G025082P01LogY ^ 2)) = N3.frac (714945786655737769502241588120245938524946841166239546105016839775878711251504161) (2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (714945786655737769502241588120245938524946841166239546105016839775878711251504161 : Int) * 2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161 = (714945786655737769502241588120245938524946841166239546105016839775878711251504161 : Int) * 2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161 := rfl
  have hBridge19 : (q11EdgeS002G025082P01LogP3 * (q11EdgeS002G025082P01LogY ^ 2)) = q11EdgeS002G025082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 3 q11EdgeS002G025082P01LogP3 q11EdgeS002G025082P01LogP4 q11EdgeS002G025082P01LogP3_exact hBridge19
theorem q11EdgeS002G025082P01LogP5_exact : (q11EdgeS002G025082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P01LogP5 := by
  have hBridge1 : q11EdgeS002G025082P01LogP5 = N3.frac (116907234958099724390143708899985470827200325483822149298196885970058907708865511674603868916109007049) (2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201) := rfl
  have hBridge2 : q11EdgeS002G025082P01LogP4 = N3.frac (714945786655737769502241588120245938524946841166239546105016839775878711251504161) (2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161) := rfl
  have hBridge3 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt4 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge8 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge10 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge9.trans hBridge8
  have hInt11 : (2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (714945786655737769502241588120245938524946841166239546105016839775878711251504161 : Int) * (163519020798696093609 : Int) * (2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201 : Int) = (116907234958099724390143708899985470827200325483822149298196885970058907708865511674603868916109007049 : Int) * 2343001866859324182727819731749348320842595846042970449471219562666208865610675210879389569584161 * 1237209250885763594057641 := rfl
  have hBridge15 : (q11EdgeS002G025082P01LogP4 * (q11EdgeS002G025082P01LogY ^ 2)) = N3.frac (116907234958099724390143708899985470827200325483822149298196885970058907708865511674603868916109007049) (2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116907234958099724390143708899985470827200325483822149298196885970058907708865511674603868916109007049 : Int) * 2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201 = (116907234958099724390143708899985470827200325483822149298196885970058907708865511674603868916109007049 : Int) * 2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201 := rfl
  have hBridge19 : (q11EdgeS002G025082P01LogP4 * (q11EdgeS002G025082P01LogY ^ 2)) = q11EdgeS002G025082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 4 q11EdgeS002G025082P01LogP4 q11EdgeS002G025082P01LogP5 q11EdgeS002G025082P01LogP4_exact hBridge19
theorem q11EdgeS002G025082P01LogP6_exact : (q11EdgeS002G025082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P01LogP6 := by
  have hBridge1 : q11EdgeS002G025082P01LogP6 = N3.frac (19116556584631559870210171602758222364447628593337153533556926131856015622478601903514123965021701081639736842056144849841) (3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841) := rfl
  have hBridge2 : q11EdgeS002G025082P01LogP5 = N3.frac (116907234958099724390143708899985470827200325483822149298196885970058907708865511674603868916109007049) (2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201) := rfl
  have hBridge3 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hInt4 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge8 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge10 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge9.trans hBridge8
  have hInt11 : (2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116907234958099724390143708899985470827200325483822149298196885970058907708865511674603868916109007049 : Int) * (163519020798696093609 : Int) * (3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841 : Int) = (19116556584631559870210171602758222364447628593337153533556926131856015622478601903514123965021701081639736842056144849841 : Int) * 2898783584520970082092626255564557058613460307721105929004630702632773970033834223615299034620943578200528427015034624201 * 1237209250885763594057641 := rfl
  have hBridge15 : (q11EdgeS002G025082P01LogP5 * (q11EdgeS002G025082P01LogY ^ 2)) = N3.frac (19116556584631559870210171602758222364447628593337153533556926131856015622478601903514123965021701081639736842056144849841) (3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19116556584631559870210171602758222364447628593337153533556926131856015622478601903514123965021701081639736842056144849841 : Int) * 3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841 = (19116556584631559870210171602758222364447628593337153533556926131856015622478601903514123965021701081639736842056144849841 : Int) * 3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841 := rfl
  have hBridge19 : (q11EdgeS002G025082P01LogP5 * (q11EdgeS002G025082P01LogY ^ 2)) = q11EdgeS002G025082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01LogY ^ 2) 5 q11EdgeS002G025082P01LogP5 q11EdgeS002G025082P01LogP6 q11EdgeS002G025082P01LogP5_exact hBridge19
def q11EdgeS002G025082P01LogPositive : QI := ⟨((1549528774759 : Rat) / 1099511627776), ((1549528774761 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G025082P01LogPositive_exact : logPos q11EdgeS002G025082P01LogArgument q11EdgeS002G025082P01LogK = q11EdgeS002G025082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082P01LogArgument q11EdgeS002G025082P01LogK q11EdgeS002G025082P01LogDown q11EdgeS002G025082P01LogUp q11EdgeS002G025082P01LogY q11EdgeS002G025082P01LogH0 q11EdgeS002G025082P01LogP6 q11EdgeS002G025082P01LogPositive
    q11EdgeS002G025082P01LogDown_exact q11EdgeS002G025082P01LogUp_exact q11EdgeS002G025082P01LogY_exact q11EdgeS002G025082P01LogH0_exact q11EdgeS002G025082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P01LogDown = N3.frac (562543269491) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082P01LogUp = N3.frac (1125086538983) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P01LogY = N3.frac (12787455603) (1112299083379) := rfl
  have hBridge7 : q11EdgeS002G025082P01LogH0 = N3.frac (1116080851695918013496619105799427773792615682321754983901120095446007983335670974253093175701859496309987085744027037008492) (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385) := rfl
  have hBridge8 : q11EdgeS002G025082P01LogP6 = N3.frac (19116556584631559870210171602758222364447628593337153533556926131856015622478601903514123965021701081639736842056144849841) (3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (562543269491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562543269490 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1112299083379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1112299083378 rfl
  have hInt15 : (0 : Int) * 1112299083379 ≤ (12787455603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12787455603 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G025082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12787455603 : Int) * (1116080851695918013496619105799427773792615682321754983901120095446007983335670974253093175701859496309987085744027037008492 : Int) * (1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915 : Int) = (14271834340419978853915971606011742480178199966930993817679552962486949570488456429477185069709806673607902184455099958177729383980676 : Int) * 1112299083379 * 1116031680040573481605661108392354467566182218472625782666782820513617978463026176091890128329063277607203444400788330317385 := rfl
  have hBridge21 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0) = N3.frac (14271834340419978853915971606011742480178199966930993817679552962486949570488456429477185069709806673607902184455099958177729383980676) (1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14271834340419978853915971606011742480178199966930993817679552962486949570488456429477185069709806673607902184455099958177729383980676 : Int) * (1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915 : Int) = (28543668680839957707831943212023484960356399933861987635359105924973899140976912858954370139419613347215804368910199916355458767961352 : Int) * 1 * 1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0)) = N3.frac (28543668680839957707831943212023484960356399933861987635359105924973899140976912858954370139419613347215804368910199916355458767961352) (1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3989151509387533155428808699066422033701156602436859356427702435532236197031628993186584694867974805143650507096621580705551254820750036077143141417264772739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12787455603 : Int) * (19116556584631559870210171602758222364447628593337153533556926131856015622478601903514123965021701081639736842056144849841 : Int) * (3989151509387533155428808699066422033701156602436859356427702435532236197031628993186584694867974805143650507096621580705551254820750036077143141417264772739 : Int) = (244452118608213383952949011649282120828575736255932192420753763584259323760919530658698149886153327513005213308396375500678889109123 : Int) * 1112299083379 * 3586401867085137970758842573053546874598890896472922567953303601058470109545589566640689435065508823451778987943656647134811479078290749167569841 := rfl
  have hBridge31 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) = N3.frac (244452118608213383952949011649282120828575736255932192420753763584259323760919530658698149886153327513005213308396375500678889109123) (3989151509387533155428808699066422033701156602436859356427702435532236197031628993186584694867974805143650507096621580705551254820750036077143141417264772739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1112299083379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12787455603 : Int) * (12787455603 : Int) * (1237209250885763594057641 : Int) = (163519020798696093609 : Int) * 1112299083379 * 1112299083379 := rfl
  have hBridge36 : (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) = N3.frac (163519020798696093609) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G025082P01LogY ^ 2) = (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogY) := pow_two q11EdgeS002G025082P01LogY
  have hBridge38 : (q11EdgeS002G025082P01LogY ^ 2) = N3.frac (163519020798696093609) (1237209250885763594057641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1237209250885763594057641 - (163519020798696093609 : Int) * 1) * (1237209250885763594057641 : Int) = (1237045731864964897964032 : Int) * 1 * 1237209250885763594057641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2)) = N3.frac (1237045731864964897964032) (1237209250885763594057641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3989151509387533155428808699066422033701156602436859356427702435532236197031628993186584694867974805143650507096621580705551254820750036077143141417264772739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1237209250885763594057641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3988624272666529264731871278546758981126295991226474939295274727859042609382718191768241649106455466439229640905282207113088647655894497882084519658523721728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1237045731864964897964032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (244452118608213383952949011649282120828575736255932192420753763584259323760919530658698149886153327513005213308396375500678889109123 : Int) * 1237209250885763594057641 * (3988624272666529264731871278546758981126295991226474939295274727859042609382718191768241649106455466439229640905282207113088647655894497882084519658523721728 : Int) = (244452118608213383952949011649282120828575736255932192420753763584259323760919530658698149886153327513005213308396375500678889109123 : Int) * 3989151509387533155428808699066422033701156602436859356427702435532236197031628993186584694867974805143650507096621580705551254820750036077143141417264772739 * (1237045731864964897964032 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2))) = N3.frac (244452118608213383952949011649282120828575736255932192420753763584259323760919530658698149886153327513005213308396375500678889109123) (3988624272666529264731871278546758981126295991226474939295274727859042609382718191768241649106455466439229640905282207113088647655894497882084519658523721728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3988624272666529264731871278546758981126295991226474939295274727859042609382718191768241649106455466439229640905282207113088647655894497882084519658523721728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1994312136333264632365935639273379490563147995613237469647637363929521304691359095884120824553227733219614820452641103556544323827947248941042259829261860864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (244452118608213383952949011649282120828575736255932192420753763584259323760919530658698149886153327513005213308396375500678889109123 : Int) * (1994312136333264632365935639273379490563147995613237469647637363929521304691359095884120824553227733219614820452641103556544323827947248941042259829261860864 : Int) = (244452118608213383952949011649282120828575736255932192420753763584259323760919530658698149886153327513005213308396375500678889109123 : Int) * 1 * 3988624272666529264731871278546758981126295991226474939295274727859042609382718191768241649106455466439229640905282207113088647655894497882084519658523721728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2)))) = N3.frac (244452118608213383952949011649282120828575736255932192420753763584259323760919530658698149886153327513005213308396375500678889109123) (1994312136333264632365935639273379490563147995613237469647637363929521304691359095884120824553227733219614820452641103556544323827947248941042259829261860864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G025082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G025082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G025082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G025082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1125086538983 : Int) * 549755813888 - (562543269491 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G025082P01LogUp - q11EdgeS002G025082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1125086538982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (562543269491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1125086538982 : Int) = (1 : Int) * 1099511627776 * (562543269491 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G025082P01LogUp - q11EdgeS002G025082P01LogDown) / q11EdgeS002G025082P01LogDown) = N3.frac (1) (1125086538982) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1994312136333264632365935639273379490563147995613237469647637363929521304691359095884120824553227733219614820452641103556544323827947248941042259829261860864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((28543668680839957707831943212023484960356399933861987635359105924973899140976912858954370139419613347215804368910199916355458767961352 : Int) * 1994312136333264632365935639273379490563147995613237469647637363929521304691359095884120824553227733219614820452641103556544323827947248941042259829261860864 - (244452118608213383952949011649282120828575736255932192420753763584259323760919530658698149886153327513005213308396375500678889109123 : Int) * 1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915) * (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 : Int) = (2522130250957195903195409448978819327167166551061630786117769322958810959248538660182747905155807796670841798972529410563685694550564889554328559779389147611 : Int) * 1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915 * 1994312136333264632365935639273379490563147995613237469647637363929521304691359095884120824553227733219614820452641103556544323827947248941042259829261860864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2))))) = N3.frac (2522130250957195903195409448978819327167166551061630786117769322958810959248538660182747905155807796670841798972529410563685694550564889554328559779389147611) (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G025082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2522130250957195903195409448978819327167166551061630786117769322958810959248538660182747905155807796670841798972529410563685694550564889554328559779389147611 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520) * (10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000 : Int) = (14741976932630958271412721445044400246188419042443171810844154776670899929793109828747792185744644588214787350378706687100205587490965265123704167591976766558773006166750443 : Int) * 109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2))))) + ((q11EdgeS002G025082P01LogK : Rat) * L2.lo)) = N3.frac (14741976932630958271412721445044400246188419042443171810844154776670899929793109828747792185744644588214787350378706687100205587490965265123704167591976766558773006166750443) (10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1994312136333264632365935639273379490563147995613237469647637363929521304691359095884120824553227733219614820452641103556544323827947248941042259829261860864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((28543668680839957707831943212023484960356399933861987635359105924973899140976912858954370139419613347215804368910199916355458767961352 : Int) * 1994312136333264632365935639273379490563147995613237469647637363929521304691359095884120824553227733219614820452641103556544323827947248941042259829261860864 + (244452118608213383952949011649282120828575736255932192420753763584259323760919530658698149886153327513005213308396375500678889109123 : Int) * 1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915) * (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 : Int) = (2522130250957195903195436338711866230639401375452912207151060466289799111789704943096742173681421497819214255769016887429712125124028813155633634457191151141 : Int) * 1241361014731055293119471568002125038565520066625590379463544997448161555431398978909492834215995764568181807614568449717027211648243915 * 1994312136333264632365935639273379490563147995613237469647637363929521304691359095884120824553227733219614820452641103556544323827947248941042259829261860864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2))))) = N3.frac (2522130250957195903195436338711866230639401375452912207151060466289799111789704943096742173681421497819214255769016887429712125124028813155633634457191151141) (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1125086538982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2522130250957195903195436338711866230639401375452912207151060466289799111789704943096742173681421497819214255769016887429712125124028813155633634457191151141 : Int) * 1125086538982 + (1 : Int) * 109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520) * (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 : Int) = (2522130251054688108192908461583012730394756202408645188899881526979868246203679934381813712624398694928316913760237119217355284249753198588708429808158078501 : Int) * 109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 * 1125086538982 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2))))) + ((q11EdgeS002G025082P01LogUp - q11EdgeS002G025082P01LogDown) / q11EdgeS002G025082P01LogDown)) = N3.frac (2522130251054688108192908461583012730394756202408645188899881526979868246203679934381813712624398694928316913760237119217355284249753198588708429808158078501) (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G025082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2522130251054688108192908461583012730394756202408645188899881526979868246203679934381813712624398694928316913760237119217355284249753198588708429808158078501 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520) * (10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000 : Int) = (14741976932640255852629235398024523052049686377540206851389051711517636209148767538273025754983749850857145024547156352103774925330948140034592815210255568312152317593029397 : Int) * 109687167498329554780126460160035871980973139758728060830620055016123671758024750273626645350427525327078815124895260695609937810537098691757324290609402347520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2))))) + ((q11EdgeS002G025082P01LogUp - q11EdgeS002G025082P01LogDown) / q11EdgeS002G025082P01LogDown)) + ((q11EdgeS002G025082P01LogK : Rat) * L2.hi)) = N3.frac (14741976932640255852629235398024523052049686377540206851389051711517636209148767538273025754983749850857145024547156352103774925330948140034592815210255568312152317593029397) (10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1549528774759 : Int) * 10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000 ≤ (14741976932630958271412721445044400246188419042443171810844154776670899929793109828747792185744644588214787350378706687100205587490965265123704167591976766558773006166750443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1082410147204607636470183041112979741862300207166225479782948213977127496417458108234216209348174172648753108369192049457042760883904794069714694970501983692665671299104768 rfl
  have hInt114 : (14741976932630958271412721445044400246188419042443171810844154776670899929793109828747792185744644588214787350378706687100205587490965265123704167591976766558773006166750443 : Int) * 1099511627776 < ((1549528774759 : Int)+1) * 10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9378173301046120472901618350492003776830969499438547167180176539605223402136843179762709654912263347099821637275879046544576369301899448231971047465850016307334328700895231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2))))) + ((q11EdgeS002G025082P01LogK : Rat) * L2.lo))) = N3.frac (1549528774759) 1099511627776 := root129_rdn_cert (1549528774759 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1549528774761 : Int)-1) * 10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000 < (14741976932640255852629235398024523052049686377540206851389051711517636209148767538273025754983749850857145024547156352103774925330948140034592815210255568312152317593029397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844625356702698260489534094410477466007682841391239676307847055727849233036498680924319426794425904257696753120544451977466239933468441221019759787039598762674606489731071 rfl
  have hInt118 : (14741976932640255852629235398024523052049686377540206851389051711517636209148767538273025754983749850857145024547156352103774925330948140034592815210255568312152317593029397 : Int) * 1099511627776 ≤ (1549528774761 : Int) * 10460583448250728109371801391604983518693269706604772646963124753582350898554301287996925864260437519748574745645071096001619130185804242301685742436352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9615958091548029848882267297194506052685586865213532970655277697854501665517802607072606437466011615490877992524526644024152890252335801080665982649312401237325393510268928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2))))) + ((q11EdgeS002G025082P01LogUp - q11EdgeS002G025082P01LogDown) / q11EdgeS002G025082P01LogDown)) + ((q11EdgeS002G025082P01LogK : Rat) * L2.hi))) = N3.frac (1549528774761) 1099511627776 := root129_rup_cert (1549528774761 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G025082P01LogPositive.lo = N3.frac (1549528774759) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G025082P01LogPositive.hi = N3.frac (1549528774761) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1549528774759 : Int) * 1099511627776 = (1549528774759 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2))))) + ((q11EdgeS002G025082P01LogK : Rat) * L2.lo))) = q11EdgeS002G025082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1549528774761 : Int) * 1099511627776 = (1549528774761 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P01LogY * q11EdgeS002G025082P01LogP6) / ((1 : Rat) - (q11EdgeS002G025082P01LogY ^ 2))))) + ((q11EdgeS002G025082P01LogUp - q11EdgeS002G025082P01LogDown) / q11EdgeS002G025082P01LogDown)) + ((q11EdgeS002G025082P01LogK : Rat) * L2.hi))) = q11EdgeS002G025082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G025082P01LogValue : QI := ⟨((1549528774759 : Rat) / 1099511627776), ((1549528774761 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G025082P01LogValue_exact : logI q11EdgeS002G025082P01LogArgument = q11EdgeS002G025082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082P01LogArgument q11EdgeS002G025082P01LogK q11EdgeS002G025082P01LogPositive q11EdgeS002G025082P01LogValue q11EdgeS002G025082P01LogK_exact q11EdgeS002G025082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P01LogArgument = N3.frac (25919077215245388307074160470218404232413969) (6332474390182284292029056461493812506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6332474390182284292029056461493812506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6332474390182284292029056461493812506249999 rfl
  have hInt7 : (0 : Int) * 6332474390182284292029056461493812506250000 < (25919077215245388307074160470218404232413969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25919077215245388307074160470218404232413968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P01LogPositive.lo = N3.frac (1549528774759) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G025082P01LogPositive.hi = N3.frac (1549528774761) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G025082P01LogValue.lo = N3.frac (1549528774759) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G025082P01LogValue.hi = N3.frac (1549528774761) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1549528774759 : Int) * 1099511627776 = (1549528774759 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G025082P01LogPositive.lo = q11EdgeS002G025082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1549528774761 : Int) * 1099511627776 = (1549528774761 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G025082P01LogPositive.hi = q11EdgeS002G025082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082P01AtanMagnitude : Rat := ((5069865282419190535063 : Rat) / 464266338825000000000)
def q11EdgeS002G025082P01AtanReduced : Rat := ((464266338825000000000 : Rat) / 5069865282419190535063)
def q11EdgeS002G025082P01AtanRatio : Rat := ((464266338825000000000 : Rat) / 5069865282419190535063)
def q11EdgeS002G025082P01AtanDown : Rat := ((100686351507 : Rat) / 1099511627776)
def q11EdgeS002G025082P01AtanUp : Rat := ((25171587877 : Rat) / 274877906944)
def q11EdgeS002G025082P01AtanIndex : Nat := 0
theorem q11EdgeS002G025082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082P01AtanArgument = q11EdgeS002G025082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082P01AtanArgument = N3.frac (5069865282419190535063) (464266338825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (464266338825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464266338824999999999 rfl
  have hInt5 : (0 : Int) * 464266338825000000000 ≤ (5069865282419190535063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069865282419190535063 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082P01AtanMagnitude = N3.frac (5069865282419190535063) (464266338825000000000) := rfl
  have hInt8 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5069865282419190535063 : Int) * 464266338825000000000 = (5069865282419190535063 : Int) * 464266338825000000000 := rfl
  have hBridge11 : q11EdgeS002G025082P01AtanArgument = q11EdgeS002G025082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082P01AtanMagnitude = q11EdgeS002G025082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G025082P01AtanMagnitude = N3.frac (5069865282419190535063) (464266338825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (464266338825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464266338824999999999 rfl
  have hInt5 : (1 : Int) * 464266338825000000000 < (5069865282419190535063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4605598943594190535062 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (464266338825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 464266338825000000000 * (5069865282419190535063 : Int) = (464266338825000000000 : Int) * 1 * (5069865282419190535063 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082P01AtanMagnitude) = N3.frac (464266338825000000000) (5069865282419190535063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082P01AtanReduced = N3.frac (464266338825000000000) (5069865282419190535063) := rfl
  have hInt14 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (464266338825000000000 : Int) * 5069865282419190535063 = (464266338825000000000 : Int) * 5069865282419190535063 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082P01AtanMagnitude) = q11EdgeS002G025082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082P01AtanIndex_exact : atIdx q11EdgeS002G025082P01AtanReduced = q11EdgeS002G025082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G025082P01AtanReduced = N3.frac (464266338825000000000) (5069865282419190535063) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5069865282419190535063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5069865282419190535062 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (464266338825000000000 : Int) * 8 < (1 : Int) * 5069865282419190535063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1355734571819190535062 rfl
  have hBridge13 : q11EdgeS002G025082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082P01AtanIndex]
theorem q11EdgeS002G025082P01AtanRatio_exact : (q11EdgeS002G025082P01AtanReduced - (q11EdgeS002G025082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082P01AtanReduced * ((q11EdgeS002G025082P01AtanIndex : Rat) / 4)) = q11EdgeS002G025082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G025082P01AtanReduced = N3.frac (464266338825000000000) (5069865282419190535063) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((464266338825000000000 : Int) * 1 - (0 : Int) * 5069865282419190535063) * (5069865282419190535063 : Int) = (464266338825000000000 : Int) * 5069865282419190535063 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082P01AtanReduced - ((q11EdgeS002G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (464266338825000000000) (5069865282419190535063) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (464266338825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5069865282419190535063 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082P01AtanReduced * ((q11EdgeS002G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082P01AtanReduced * ((q11EdgeS002G025082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (464266338825000000000 : Int) * 1 * (5069865282419190535063 : Int) = (464266338825000000000 : Int) * 5069865282419190535063 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P01AtanReduced - ((q11EdgeS002G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P01AtanReduced * ((q11EdgeS002G025082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (464266338825000000000) (5069865282419190535063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082P01AtanRatio = N3.frac (464266338825000000000) (5069865282419190535063) := rfl
  have hInt35 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5069865282419190535063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (464266338825000000000 : Int) * 5069865282419190535063 = (464266338825000000000 : Int) * 5069865282419190535063 := rfl
  have hBridge38 : ((q11EdgeS002G025082P01AtanReduced - ((q11EdgeS002G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P01AtanReduced * ((q11EdgeS002G025082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082P01AtanDown_exact : rdn q11EdgeS002G025082P01AtanRatio = q11EdgeS002G025082P01AtanDown := by
  have hBridge1 : q11EdgeS002G025082P01AtanRatio = N3.frac (464266338825000000000) (5069865282419190535063) := rfl
  have hInt2 : 0 < (5069865282419190535063 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100686351507 : Int) * 5069865282419190535063 ≤ (464266338825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4285251667439373610059 rfl
  have hInt4 : (464266338825000000000 : Int) * 1099511627776 < ((100686351507 : Int)+1) * 5069865282419190535063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784613614979816925003 rfl
  have hBridge5 : (rdn q11EdgeS002G025082P01AtanRatio) = N3.frac (100686351507) 1099511627776 := root129_rdn_cert (100686351507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100686351507 : Int) * 1099511627776 = (100686351507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082P01AtanRatio) = q11EdgeS002G025082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082P01AtanUp_exact : rup q11EdgeS002G025082P01AtanRatio = q11EdgeS002G025082P01AtanUp := by
  have hBridge1 : q11EdgeS002G025082P01AtanRatio = N3.frac (464266338825000000000) (5069865282419190535063) := rfl
  have hInt2 : 0 < (5069865282419190535063 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100686351508 : Int)-1) * 5069865282419190535063 < (464266338825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4285251667439373610058 rfl
  have hInt4 : (464266338825000000000 : Int) * 1099511627776 ≤ (100686351508 : Int) * 5069865282419190535063 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784613614979816925004 rfl
  have hBridge5 : (rup q11EdgeS002G025082P01AtanRatio) = N3.frac (100686351508) 1099511627776 := root129_rup_cert (100686351508 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P01AtanUp = N3.frac (25171587877) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100686351508 : Int) * 274877906944 = (25171587877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082P01AtanRatio) = q11EdgeS002G025082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082P01AtanH0 : Rat := ((141628737306484763948597000633263157675770505971861935600369912565770604491594140726627662969699484645893507833736188900691 : Rat) / (55 * 2 ^ 400))
def q11EdgeS002G025082P01AtanH1 : Rat := ((116891713892787919598626281725196553762719814175628549587464296473821946700862770281558090108947183 : Rat) / (165 * 2 ^ 320))
def q11EdgeS002G025082P01AtanH2 : Rat := ((19319657796538996513961899775324312716568971842301172893190559518769302051 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G025082P01AtanH3 : Rat := ((15972382443618739234518199483933092746109590762871 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G025082P01AtanH4 : Rat := ((13206944343342800471228495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G025082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P01AtanP1 : Rat := ((10137741379791161171049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G025082P01AtanP2 : Rat := ((102773800283529996324029024271717625035760401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G025082P01AtanP3 : Rat := ((1041894207892734616107300571475624574829311532541278258357341830649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G025082P01AtanP4 : Rat := ((10562454024718910352802247084897217720083275450106262466678075422831335458814056279680801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G025082P01AtanP5 : Rat := ((107079427238534589822742665184522925585266190149620105046382637070745732311069993806162739684538633783082330249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G025082P01AtanP6 : Rat := ((1085543540440428899618105806452734697400253328085912622758200124930208842443823528608954924753841604068770779872136642815578595761201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G025082P01AtanH6_exact : hsum (-q11EdgeS002G025082P01AtanDown ^ 2) 6 0 = q11EdgeS002G025082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge8 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (-10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082P01AtanH5_exact : hsum (-q11EdgeS002G025082P01AtanDown ^ 2) 5 1 = q11EdgeS002G025082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge8 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (-10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10137741379791161171049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH6)) = q11EdgeS002G025082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P01AtanDown ^ 2) 5 0 q11EdgeS002G025082P01AtanH6 q11EdgeS002G025082P01AtanH5 q11EdgeS002G025082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_98e58850c2ab95c1 : q11EdgeS002G025082P01AtanH4 = N3.frac (13206944343342800471228495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanH4_exact : hsum (-q11EdgeS002G025082P01AtanDown ^ 2) 4 2 = q11EdgeS002G025082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge8 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (-10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P01AtanH4 = N3.frac (13206944343342800471228495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98e58850c2ab95c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10137741379791161171049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10137741379791161171049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH5) = N3.frac (-10137741379791161171049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10137741379791161171049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13206944343342800471228495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH5)) = N3.frac (13206944343342800471228495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13206944343342800471228495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13206944343342800471228495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH5)) = q11EdgeS002G025082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P01AtanDown ^ 2) 4 1 q11EdgeS002G025082P01AtanH5 q11EdgeS002G025082P01AtanH4 q11EdgeS002G025082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_40625b1e4fb7a4be : q11EdgeS002G025082P01AtanH3 = N3.frac (15972382443618739234518199483933092746109590762871) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanH3_exact : hsum (-q11EdgeS002G025082P01AtanDown ^ 2) 3 3 = q11EdgeS002G025082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge8 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (-10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P01AtanH3 = N3.frac (15972382443618739234518199483933092746109590762871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40625b1e4fb7a4be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P01AtanH4 = N3.frac (13206944343342800471228495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_98e58850c2ab95c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10137741379791161171049 : Int) * (13206944343342800471228495 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14876509574456123674619096563717210015095315695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH4) = N3.frac (-14876509574456123674619096563717210015095315695) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14876509574456123674619096563717210015095315695 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15972382443618739234518199483933092746109590762871 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH4)) = N3.frac (15972382443618739234518199483933092746109590762871) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15972382443618739234518199483933092746109590762871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15972382443618739234518199483933092746109590762871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH4)) = q11EdgeS002G025082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P01AtanDown ^ 2) 3 2 q11EdgeS002G025082P01AtanH4 q11EdgeS002G025082P01AtanH3 q11EdgeS002G025082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_127a4d8cd5fe9973 : q11EdgeS002G025082P01AtanH2 = N3.frac (19319657796538996513961899775324312716568971842301172893190559518769302051) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanH2_exact : hsum (-q11EdgeS002G025082P01AtanDown ^ 2) 2 4 = q11EdgeS002G025082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge8 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (-10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P01AtanH2 = N3.frac (19319657796538996513961899775324312716568971842301172893190559518769302051) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_127a4d8cd5fe9973
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P01AtanH3 = N3.frac (15972382443618739234518199483933092746109590762871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40625b1e4fb7a4be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10137741379791161171049 : Int) * (15972382443618739234518199483933092746109590762871 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-23131983204646222290874546569558191506670204666127129229421739089903097 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH3) = N3.frac (-23131983204646222290874546569558191506670204666127129229421739089903097) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-23131983204646222290874546569558191506670204666127129229421739089903097 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19319657796538996513961899775324312716568971842301172893190559518769302051 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH3)) = N3.frac (19319657796538996513961899775324312716568971842301172893190559518769302051) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19319657796538996513961899775324312716568971842301172893190559518769302051 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19319657796538996513961899775324312716568971842301172893190559518769302051 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH3)) = q11EdgeS002G025082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P01AtanDown ^ 2) 2 3 q11EdgeS002G025082P01AtanH3 q11EdgeS002G025082P01AtanH2 q11EdgeS002G025082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74584d3512a90f5c : q11EdgeS002G025082P01AtanH1 = N3.frac (116891713892787919598626281725196553762719814175628549587464296473821946700862770281558090108947183) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanH1_exact : hsum (-q11EdgeS002G025082P01AtanDown ^ 2) 1 5 = q11EdgeS002G025082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge8 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (-10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P01AtanH1 = N3.frac (116891713892787919598626281725196553762719814175628549587464296473821946700862770281558090108947183) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74584d3512a90f5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P01AtanH2 = N3.frac (19319657796538996513961899775324312716568971842301172893190559518769302051) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_127a4d8cd5fe9973
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-10137741379791161171049 : Int) * (19319657796538996513961899775324312716568971842301172893190559518769302051 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-195857694287378311033304038042937513476311517995784253207663985466712739024153323234941557521499 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH2) = N3.frac (-195857694287378311033304038042937513476311517995784253207663985466712739024153323234941557521499) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-195857694287378311033304038042937513476311517995784253207663985466712739024153323234941557521499 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116891713892787919598626281725196553762719814175628549587464296473821946700862770281558090108947183 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH2)) = N3.frac (116891713892787919598626281725196553762719814175628549587464296473821946700862770281558090108947183) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116891713892787919598626281725196553762719814175628549587464296473821946700862770281558090108947183 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116891713892787919598626281725196553762719814175628549587464296473821946700862770281558090108947183 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH2)) = q11EdgeS002G025082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P01AtanDown ^ 2) 1 4 q11EdgeS002G025082P01AtanH2 q11EdgeS002G025082P01AtanH1 q11EdgeS002G025082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2c4210c4d2d6f5a : q11EdgeS002G025082P01AtanH0 = N3.frac (141628737306484763948597000633263157675770505971861935600369912565770604491594140726627662969699484645893507833736188900691) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanH0_exact : hsum (-q11EdgeS002G025082P01AtanDown ^ 2) 0 6 = q11EdgeS002G025082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge8 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (-10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P01AtanH0 = N3.frac (141628737306484763948597000633263157675770505971861935600369912565770604491594140726627662969699484645893507833736188900691) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2c4210c4d2d6f5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P01AtanH1 = N3.frac (116891713892787919598626281725196553762719814175628549587464296473821946700862770281558090108947183) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74584d3512a90f5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-10137741379791161171049 : Int) * (116891713892787919598626281725196553762719814175628549587464296473821946700862770281558090108947183 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-395005988295208482478553826902495412363312633745357605316352043965014719332124978002831460708096083081166624764923234989 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH1) = N3.frac (-395005988295208482478553826902495412363312633745357605316352043965014719332124978002831460708096083081166624764923234989) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-395005988295208482478553826902495412363312633745357605316352043965014719332124978002831460708096083081166624764923234989 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141628737306484763948597000633263157675770505971861935600369912565770604491594140726627662969699484645893507833736188900691 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH1)) = N3.frac (141628737306484763948597000633263157675770505971861935600369912565770604491594140726627662969699484645893507833736188900691) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141628737306484763948597000633263157675770505971861935600369912565770604491594140726627662969699484645893507833736188900691 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141628737306484763948597000633263157675770505971861935600369912565770604491594140726627662969699484645893507833736188900691 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P01AtanDown ^ 2)) * q11EdgeS002G025082P01AtanH1)) = q11EdgeS002G025082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P01AtanDown ^ 2) 0 5 q11EdgeS002G025082P01AtanH1 q11EdgeS002G025082P01AtanH0 q11EdgeS002G025082P01AtanH1_exact hBridge33
theorem q11EdgeS002G025082P01AtanP0_exact : (q11EdgeS002G025082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G025082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e7c0facb93f36b2 : q11EdgeS002G025082P01AtanP1 = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanP1_exact : (q11EdgeS002G025082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G025082P01AtanP1 = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e7c0facb93f36b2
  have hBridge2 : q11EdgeS002G025082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge10 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10137741379791161171049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P01AtanP0 * (q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10137741379791161171049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10137741379791161171049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P01AtanP0 * (q11EdgeS002G025082P01AtanDown ^ 2)) = q11EdgeS002G025082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01AtanDown ^ 2) 0 q11EdgeS002G025082P01AtanP0 q11EdgeS002G025082P01AtanP1 q11EdgeS002G025082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b4a69f570aa3416d : q11EdgeS002G025082P01AtanP2 = N3.frac (102773800283529996324029024271717625035760401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanP2_exact : (q11EdgeS002G025082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G025082P01AtanP2 = N3.frac (102773800283529996324029024271717625035760401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4a69f570aa3416d
  have hBridge2 : q11EdgeS002G025082P01AtanP1 = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e7c0facb93f36b2
  have hBridge3 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge10 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10137741379791161171049 : Int) * (10137741379791161171049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (102773800283529996324029024271717625035760401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P01AtanP1 * (q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (102773800283529996324029024271717625035760401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102773800283529996324029024271717625035760401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (102773800283529996324029024271717625035760401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P01AtanP1 * (q11EdgeS002G025082P01AtanDown ^ 2)) = q11EdgeS002G025082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01AtanDown ^ 2) 1 q11EdgeS002G025082P01AtanP1 q11EdgeS002G025082P01AtanP2 q11EdgeS002G025082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac96803ab4f0639d : q11EdgeS002G025082P01AtanP3 = N3.frac (1041894207892734616107300571475624574829311532541278258357341830649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanP3_exact : (q11EdgeS002G025082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G025082P01AtanP3 = N3.frac (1041894207892734616107300571475624574829311532541278258357341830649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac96803ab4f0639d
  have hBridge2 : q11EdgeS002G025082P01AtanP2 = N3.frac (102773800283529996324029024271717625035760401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4a69f570aa3416d
  have hBridge3 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge10 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102773800283529996324029024271717625035760401 : Int) * (10137741379791161171049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1041894207892734616107300571475624574829311532541278258357341830649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P01AtanP2 * (q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (1041894207892734616107300571475624574829311532541278258357341830649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1041894207892734616107300571475624574829311532541278258357341830649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1041894207892734616107300571475624574829311532541278258357341830649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P01AtanP2 * (q11EdgeS002G025082P01AtanDown ^ 2)) = q11EdgeS002G025082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01AtanDown ^ 2) 2 q11EdgeS002G025082P01AtanP2 q11EdgeS002G025082P01AtanP3 q11EdgeS002G025082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_46dd4190cdc0d2e8 : q11EdgeS002G025082P01AtanP4 = N3.frac (10562454024718910352802247084897217720083275450106262466678075422831335458814056279680801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanP4_exact : (q11EdgeS002G025082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G025082P01AtanP4 = N3.frac (10562454024718910352802247084897217720083275450106262466678075422831335458814056279680801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_46dd4190cdc0d2e8
  have hBridge2 : q11EdgeS002G025082P01AtanP3 = N3.frac (1041894207892734616107300571475624574829311532541278258357341830649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ac96803ab4f0639d
  have hBridge3 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge10 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1041894207892734616107300571475624574829311532541278258357341830649 : Int) * (10137741379791161171049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10562454024718910352802247084897217720083275450106262466678075422831335458814056279680801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P01AtanP3 * (q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (10562454024718910352802247084897217720083275450106262466678075422831335458814056279680801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10562454024718910352802247084897217720083275450106262466678075422831335458814056279680801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10562454024718910352802247084897217720083275450106262466678075422831335458814056279680801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P01AtanP3 * (q11EdgeS002G025082P01AtanDown ^ 2)) = q11EdgeS002G025082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01AtanDown ^ 2) 3 q11EdgeS002G025082P01AtanP3 q11EdgeS002G025082P01AtanP4 q11EdgeS002G025082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7c4d482bfc69ec0e : q11EdgeS002G025082P01AtanP5 = N3.frac (107079427238534589822742665184522925585266190149620105046382637070745732311069993806162739684538633783082330249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanP5_exact : (q11EdgeS002G025082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G025082P01AtanP5 = N3.frac (107079427238534589822742665184522925585266190149620105046382637070745732311069993806162739684538633783082330249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c4d482bfc69ec0e
  have hBridge2 : q11EdgeS002G025082P01AtanP4 = N3.frac (10562454024718910352802247084897217720083275450106262466678075422831335458814056279680801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_46dd4190cdc0d2e8
  have hBridge3 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge10 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10562454024718910352802247084897217720083275450106262466678075422831335458814056279680801 : Int) * (10137741379791161171049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (107079427238534589822742665184522925585266190149620105046382637070745732311069993806162739684538633783082330249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P01AtanP4 * (q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (107079427238534589822742665184522925585266190149620105046382637070745732311069993806162739684538633783082330249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107079427238534589822742665184522925585266190149620105046382637070745732311069993806162739684538633783082330249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (107079427238534589822742665184522925585266190149620105046382637070745732311069993806162739684538633783082330249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P01AtanP4 * (q11EdgeS002G025082P01AtanDown ^ 2)) = q11EdgeS002G025082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01AtanDown ^ 2) 4 q11EdgeS002G025082P01AtanP4 q11EdgeS002G025082P01AtanP5 q11EdgeS002G025082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0346ef56e6a98f95 : q11EdgeS002G025082P01AtanP6 = N3.frac (1085543540440428899618105806452734697400253328085912622758200124930208842443823528608954924753841604068770779872136642815578595761201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanP6_exact : (q11EdgeS002G025082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G025082P01AtanP6 = N3.frac (1085543540440428899618105806452734697400253328085912622758200124930208842443823528608954924753841604068770779872136642815578595761201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0346ef56e6a98f95
  have hBridge2 : q11EdgeS002G025082P01AtanP5 = N3.frac (107079427238534589822742665184522925585266190149620105046382637070745732311069993806162739684538633783082330249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c4d482bfc69ec0e
  have hBridge3 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100686351507 : Int) * (100686351507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10137741379791161171049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P01AtanDown ^ 2) = (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanDown) := pow_two q11EdgeS002G025082P01AtanDown
  have hBridge10 : (q11EdgeS002G025082P01AtanDown ^ 2) = N3.frac (10137741379791161171049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107079427238534589822742665184522925585266190149620105046382637070745732311069993806162739684538633783082330249 : Int) * (10137741379791161171049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1085543540440428899618105806452734697400253328085912622758200124930208842443823528608954924753841604068770779872136642815578595761201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P01AtanP5 * (q11EdgeS002G025082P01AtanDown ^ 2)) = N3.frac (1085543540440428899618105806452734697400253328085912622758200124930208842443823528608954924753841604068770779872136642815578595761201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1085543540440428899618105806452734697400253328085912622758200124930208842443823528608954924753841604068770779872136642815578595761201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1085543540440428899618105806452734697400253328085912622758200124930208842443823528608954924753841604068770779872136642815578595761201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P01AtanP5 * (q11EdgeS002G025082P01AtanDown ^ 2)) = q11EdgeS002G025082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P01AtanDown ^ 2) 5 q11EdgeS002G025082P01AtanP5 q11EdgeS002G025082P01AtanP6 q11EdgeS002G025082P01AtanP5_exact hBridge19
def q11EdgeS002G025082P01AtanSeries : QI := ⟨((224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171 : Rat) / (715 * 2 ^ 520)), ((224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G025082P01AtanShifted : QI := ⟨((224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171 : Rat) / (715 * 2 ^ 520)), ((224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G025082P01AtanPositive : QI := ⟨((69253572186117605483619213497039042800956065089005794605948118901018001278407200224027726650192407553685379025623760258620564765837275654523951934454374986874954414952156239 : Rat) / (13637542724609375 * 2 ^ 520)), ((69253572186160407782389746934295611590723409822052628833286861071336447378494284715793686292265974274086239952452014421602542623498355450440424759111748868528262827038077873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS002G025082P01AtanValue : QI := ⟨((406675627581 : Rat) / 274877906944), ((813351255163 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e4f47093a4eb2031 : q11EdgeS002G025082P01AtanSeries.lo = N3.frac (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c8da2390721092a : q11EdgeS002G025082P01AtanSeries.hi = N3.frac (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanSeries_exact : atser q11EdgeS002G025082P01AtanRatio = q11EdgeS002G025082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082P01AtanRatio q11EdgeS002G025082P01AtanDown q11EdgeS002G025082P01AtanUp q11EdgeS002G025082P01AtanH0 q11EdgeS002G025082P01AtanP6 q11EdgeS002G025082P01AtanSeries
    q11EdgeS002G025082P01AtanDown_exact q11EdgeS002G025082P01AtanUp_exact q11EdgeS002G025082P01AtanH0_exact q11EdgeS002G025082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P01AtanDown = N3.frac (100686351507) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082P01AtanUp = N3.frac (25171587877) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G025082P01AtanH0 = N3.frac (141628737306484763948597000633263157675770505971861935600369912565770604491594140726627662969699484645893507833736188900691) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2c4210c4d2d6f5a
  have hBridge7 : q11EdgeS002G025082P01AtanP6 = N3.frac (1085543540440428899618105806452734697400253328085912622758200124930208842443823528608954924753841604068770779872136642815578595761201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0346ef56e6a98f95
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (100686351507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100686351507 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (100686351507 : Int) * (141628737306484763948597000633263157675770505971861935600369912565770604491594140726627662969699484645893507833736188900691 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (14260080827933289333468358885246635890175394301346133499132242095824035340168520679982857268477089801213183153836820028761525941191337 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanH0) = N3.frac (14260080827933289333468358885246635890175394301346133499132242095824035340168520679982857268477089801213183153836820028761525941191337) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (100686351507 : Int) * (1085543540440428899618105806452734697400253328085912622758200124930208842443823528608954924753841604068770779872136642815578595761201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (109299418488938293780789819290017754523857185662504793829920425645374321353218396702598306301684031195868976143616470533664252668397744118479907 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanP6) = N3.frac (109299418488938293780789819290017754523857185662504793829920425645374321353218396702598306301684031195868976143616470533664252668397744118479907) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (109299418488938293780789819290017754523857185662504793829920425645374321353218396702598306301684031195868976143616470533664252668397744118479907 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (109299418488938293780789819290017754523857185662504793829920425645374321353218396702598306301684031195868976143616470533664252668397744118479907 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanP6) / (13 : Rat)) = N3.frac (109299418488938293780789819290017754523857185662504793829920425645374321353218396702598306301684031195868976143616470533664252668397744118479907) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((14260080827933289333468358885246635890175394301346133499132242095824035340168520679982857268477089801213183153836820028761525941191337 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (109299418488938293780789819290017754523857185662504793829920425645374321353218396702598306301684031195868976143616470533664252668397744118479907 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanH0) - ((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanP6) / (13 : Rat))) = N3.frac (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((14260080827933289333468358885246635890175394301346133499132242095824035340168520679982857268477089801213183153836820028761525941191337 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (109299418488938293780789819290017754523857185662504793829920425645374321353218396702598306301684031195868976143616470533664252668397744118479907 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (224111938734847462207478497648713980043525706197602719895429942877231403866985094083099562459459788663823196953033405440622091734564530460467944806987347159941 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanH0) + ((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanP6) / (13 : Rat))) = N3.frac (224111938734847462207478497648713980043525706197602719895429942877231403866985094083099562459459788663823196953033405440622091734564530460467944806987347159941) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25171587877 : Int) * 1099511627776 - (100686351507 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G025082P01AtanUp - q11EdgeS002G025082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((224111938734847462207478497648713980043525706197602719895429942877231403866985094083099562459459788663823196953033405440622091734564530460467944806987347159941 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanH0) + ((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P01AtanUp - q11EdgeS002G025082P01AtanDown)) = N3.frac (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082P01AtanSeries.lo = N3.frac (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4f47093a4eb2031
  have hBridge52 : q11EdgeS002G025082P01AtanSeries.hi = N3.frac (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c8da2390721092a
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanH0) - ((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanP6) / (13 : Rat))) = q11EdgeS002G025082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanH0) + ((q11EdgeS002G025082P01AtanDown * q11EdgeS002G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P01AtanUp - q11EdgeS002G025082P01AtanDown)) = q11EdgeS002G025082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2d9e19c965f52bf8 : q11EdgeS002G025082P01AtanShifted.lo = N3.frac (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a85eb88460d5196 : q11EdgeS002G025082P01AtanShifted.hi = N3.frac (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanShifted_exact : atanS q11EdgeS002G025082P01AtanReduced = q11EdgeS002G025082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082P01AtanReduced q11EdgeS002G025082P01AtanRatio q11EdgeS002G025082P01AtanIndex q11EdgeS002G025082P01AtanSeries q11EdgeS002G025082P01AtanShifted
    q11EdgeS002G025082P01AtanIndex_exact q11EdgeS002G025082P01AtanRatio_exact q11EdgeS002G025082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P01AtanSeries.lo = N3.frac (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4f47093a4eb2031
  have hBridge5 : q11EdgeS002G025082P01AtanSeries.hi = N3.frac (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c8da2390721092a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082P01AtanSeries.lo) = N3.frac (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082P01AtanSeries.hi) = N3.frac (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082P01AtanShifted.lo = N3.frac (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d9e19c965f52bf8
  have hBridge17 : q11EdgeS002G025082P01AtanShifted.hi = N3.frac (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a85eb88460d5196
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082P01AtanSeries.lo) = q11EdgeS002G025082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082P01AtanSeries.hi) = q11EdgeS002G025082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0e3075bd006ff3d6 : q11EdgeS002G025082P01AtanPositive.lo = N3.frac (69253572186117605483619213497039042800956065089005794605948118901018001278407200224027726650192407553685379025623760258620564765837275654523951934454374986874954414952156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f597d4d808bfe91 : q11EdgeS002G025082P01AtanPositive.hi = N3.frac (69253572186160407782389746934295611590723409822052628833286861071336447378494284715793686292265974274086239952452014421602542623498355450440424759111748868528262827038077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P01AtanPositive_exact : atanP q11EdgeS002G025082P01AtanMagnitude = q11EdgeS002G025082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082P01AtanMagnitude q11EdgeS002G025082P01AtanReduced q11EdgeS002G025082P01AtanShifted q11EdgeS002G025082P01AtanPositive
    q11EdgeS002G025082P01AtanReduced_exact q11EdgeS002G025082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P01AtanMagnitude = N3.frac (5069865282419190535063) (464266338825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (464266338825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464266338824999999999 rfl
  have hInt7 : (1 : Int) * 464266338825000000000 < (5069865282419190535063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4605598943594190535062 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082P01AtanShifted.lo = N3.frac (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d9e19c965f52bf8
  have hBridge24 : q11EdgeS002G025082P01AtanShifted.hi = N3.frac (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a85eb88460d5196
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (224111938737079512420954432094151822062827820106212967567435397250095701093117234876355694877845807527513593712412681696373897469934775763078635930981344635781 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (69253572186117605483619213497039042800956065089005794605948118901018001278407200224027726650192407553685379025623760258620564765837275654523951934454374986874954414952156239 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P01AtanShifted.hi) = N3.frac (69253572186117605483619213497039042800956065089005794605948118901018001278407200224027726650192407553685379025623760258620564765837275654523951934454374986874954414952156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (224111938734835439271444714436398093163403804244605095605007067349910112620164102907750708435822502850130011709601859853246293922805827392674421055134314370171 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (69253572186160407782389746934295611590723409822052628833286861071336447378494284715793686292265974274086239952452014421602542623498355450440424759111748868528262827038077873 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P01AtanShifted.lo) = N3.frac (69253572186160407782389746934295611590723409822052628833286861071336447378494284715793686292265974274086239952452014421602542623498355450440424759111748868528262827038077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082P01AtanPositive.lo = N3.frac (69253572186117605483619213497039042800956065089005794605948118901018001278407200224027726650192407553685379025623760258620564765837275654523951934454374986874954414952156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e3075bd006ff3d6
  have hBridge46 : q11EdgeS002G025082P01AtanPositive.hi = N3.frac (69253572186160407782389746934295611590723409822052628833286861071336447378494284715793686292265974274086239952452014421602542623498355450440424759111748868528262827038077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f597d4d808bfe91
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (69253572186117605483619213497039042800956065089005794605948118901018001278407200224027726650192407553685379025623760258620564765837275654523951934454374986874954414952156239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (69253572186117605483619213497039042800956065089005794605948118901018001278407200224027726650192407553685379025623760258620564765837275654523951934454374986874954414952156239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P01AtanShifted.hi) = q11EdgeS002G025082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (69253572186160407782389746934295611590723409822052628833286861071336447378494284715793686292265974274086239952452014421602542623498355450440424759111748868528262827038077873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (69253572186160407782389746934295611590723409822052628833286861071336447378494284715793686292265974274086239952452014421602542623498355450440424759111748868528262827038077873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P01AtanShifted.lo) = q11EdgeS002G025082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082P01AtanValue_exact : atanI q11EdgeS002G025082P01AtanArgument = q11EdgeS002G025082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082P01AtanArgument q11EdgeS002G025082P01AtanMagnitude q11EdgeS002G025082P01AtanPositive q11EdgeS002G025082P01AtanValue
    q11EdgeS002G025082P01AtanMagnitude_exact q11EdgeS002G025082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P01AtanArgument = N3.frac (5069865282419190535063) (464266338825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (464266338825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464266338824999999999 rfl
  have hInt7 : (0 : Int) * 464266338825000000000 ≤ (5069865282419190535063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069865282419190535063 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P01AtanPositive.lo = N3.frac (69253572186117605483619213497039042800956065089005794605948118901018001278407200224027726650192407553685379025623760258620564765837275654523951934454374986874954414952156239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e3075bd006ff3d6
  have hBridge10 : q11EdgeS002G025082P01AtanPositive.hi = N3.frac (69253572186160407782389746934295611590723409822052628833286861071336447378494284715793686292265974274086239952452014421602542623498355450440424759111748868528262827038077873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f597d4d808bfe91
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1626702510324 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (69253572186117605483619213497039042800956065089005794605948118901018001278407200224027726650192407553685379025623760258620564765837275654523951934454374986874954414952156239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20972741049484018754154334921528478024438046580798018960108061361965612864339956843598345652650064842549744881515776707638340968189067252968870163714880949843059503964094464 rfl
  have hInt13 : (69253572186117605483619213497039042800956065089005794605948118901018001278407200224027726650192407553685379025623760258620564765837275654523951934454374986874954414952156239 : Int) * 1099511627776 < ((1626702510324 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25836744643430809987034277743106189852259934677617807529503005201809100424246889291232416667610364604707934701508332307793465800417093867693727780813195850156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS002G025082P01AtanPositive.lo) = N3.frac (1626702510324) 1099511627776 := root129_rdn_cert (1626702510324 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1626702510326 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (69253572186160407782389746934295611590723409822052628833286861071336447378494284715793686292265974274086239952452014421602542623498355450440424759111748868528262827038077873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21224880550313093114772036042505349909404946667233836705706698583860184471389065591797264022482100284021828827054544121129612729529819303804058317243518418188546876477800447 rfl
  have hInt17 : (69253572186160407782389746934295611590723409822052628833286861071336447378494284715793686292265974274086239952452014421602542623498355450440424759111748868528262827038077873 : Int) * 1099511627776 ≤ (1626702510326 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25584605142601735626416576622129317967293034591181989783904367979914528817197780543033498297778329163235850755969564894302194039076341816858539627284558381811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS002G025082P01AtanPositive.hi) = N3.frac (1626702510326) 1099511627776 := root129_rup_cert (1626702510326 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082P01AtanValue.lo = N3.frac (406675627581) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G025082P01AtanValue.hi = N3.frac (813351255163) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626702510324 : Int) * 274877906944 = (406675627581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082P01AtanPositive.lo) = q11EdgeS002G025082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626702510326 : Int) * 549755813888 = (813351255163 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082P01AtanPositive.hi) = q11EdgeS002G025082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082P01 : EV := ⟨⟨((-354151599541 : Rat) / 1099511627776), ((-177075799769 : Rat) / 549755813888)⟩, ⟨((1549528774759 : Rat) / 2199023255552), ((1549528774761 : Rat) / 2199023255552)⟩, ⟨((406675627581 : Rat) / 274877906944), ((813351255163 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G025082P01AtU_exact : edge q11EdgeS002G025082P01U q11EdgeS002G025082Y = q11EdgeS002G025082P01 := by
  refine q11Edge082_exact q11EdgeS002G025082P01U q11EdgeS002G025082Y q11EdgeS002G025082P01LogArgument q11EdgeS002G025082P01AtanArgument q11EdgeS002G025082P01LogValue q11EdgeS002G025082P01AtanValue q11EdgeS002G025082P01
    q11EdgeS002G025082P01LogArgument_exact q11EdgeS002G025082P01AtanArgument_exact q11EdgeS002G025082P01LogValue_exact q11EdgeS002G025082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P01U = N3.frac (5069865282419190535063) (2516440817937565622500) := rfl
  have hBridge5 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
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
  have hInt17 : 0 < (2516440817937565622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2516440817937565622499 rfl
  have hInt18 : (0 : Int) * 2516440817937565622500 ≤ (5069865282419190535063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069865282419190535063 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082P01LogValue.lo = N3.frac (1549528774759) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G025082P01LogValue.hi = N3.frac (1549528774761) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1549528774759 : Int) * (2199023255552 : Int) = (1549528774759 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.lo) = N3.frac (1549528774759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1549528774761 : Int) * (2199023255552 : Int) = (1549528774761 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.hi) = N3.frac (1549528774761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082P01AtanValue.lo = N3.frac (406675627581) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G025082P01AtanValue.hi = N3.frac (813351255163) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1549528774759 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-649494480793 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.lo) - (1 : Rat)) = N3.frac (-649494480793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5069865282419190535063 : Int) * (-649494480793 : Int) * (5533711879865003273467587461120000 : Int) = (-3292849519295308467550083046544959 : Int) * 2516440817937565622500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3292849519295308467550083046544959) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9439328397695488662437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (406675627581 : Int) * (9439328397695488662437888 : Int) = (2576498426670170048203125 : Int) * 4395529812991381 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082P01AtanValue.lo) = N3.frac (2576498426670170048203125) (9439328397695488662437888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9439328397695488662437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3292849519295308467550083046544959 : Int) * 9439328397695488662437888 + (2576498426670170048203125 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (-1782403081644187978491483046544959 : Int) * 5533711879865003273467587461120000 * 9439328397695488662437888 := rfl
  have hBridge57 : ((q11EdgeS002G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P01AtanValue.lo)) = N3.frac (-1782403081644187978491483046544959) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1549528774761 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-649494480791 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.hi) - (1 : Rat)) = N3.frac (-649494480791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2516440817937565622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5069865282419190535063 : Int) * (-649494480791 : Int) * (5533711879865003273467587461120000 : Int) = (-3292849519285168736985244665474833 : Int) * 2516440817937565622500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3292849519285168736985244665474833) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (813351255163 : Int) * (18878656795390977324875776 : Int) = (5152996853346675608671875 : Int) * 4395529812991381 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082P01AtanValue.hi) = N3.frac (5152996853346675608671875) (18878656795390977324875776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3292849519285168736985244665474833 : Int) * 18878656795390977324875776 + (5152996853346675608671875 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (-1782403081632191182571344665474833 : Int) * 5533711879865003273467587461120000 * 18878656795390977324875776 := rfl
  have hBridge77 : ((q11EdgeS002G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P01AtanValue.hi)) = N3.frac (-1782403081632191182571344665474833) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-354151599541 : Int) * 5533711879865003273467587461120000 ≤ (-1782403081644187978491483046544959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1665189764845743515007704488738816 rfl
  have hInt80 : (-1782403081644187978491483046544959 : Int) * 1099511627776 < ((-354151599541 : Int)+1) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3868522115019259758459882972381183 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P01AtanValue.lo))) = N3.frac (-354151599541) 1099511627776 := root129_rdn_cert (-354151599541 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-354151599538 : Int)-1) * 5533711879865003273467587461120000 < (-1782403081632191182571344665474833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3788382615363564037660152631918591 rfl
  have hInt84 : (-1782403081632191182571344665474833 : Int) * 1099511627776 ≤ (-354151599538 : Int) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1745329264501439235807434829201408 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P01AtanValue.hi))) = N3.frac (-354151599538) 1099511627776 := root129_rup_cert (-354151599538 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082P01.g.lo = N3.frac (-354151599541) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-354151599541 : Int) * 1099511627776 = (-354151599541 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P01AtanValue.lo))) = q11EdgeS002G025082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082P01.g.hi = N3.frac (-177075799769) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-354151599538 : Int) * 549755813888 = (-177075799769 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P01AtanValue.hi))) = q11EdgeS002G025082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082P01.l.lo = N3.frac (1549528774759) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1549528774759 : Int) * 2199023255552 = (1549528774759 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.lo) = q11EdgeS002G025082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082P01.l.hi = N3.frac (1549528774761) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1549528774761 : Int) * 2199023255552 = (1549528774761 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P01LogValue.hi) = q11EdgeS002G025082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082P01.a.lo = N3.frac (406675627581) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (406675627581 : Int) * 274877906944 = (406675627581 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G025082P01AtanValue.lo = q11EdgeS002G025082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082P01.a.hi = N3.frac (813351255163) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (813351255163 : Int) * 549755813888 = (813351255163 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G025082P01AtanValue.hi = q11EdgeS002G025082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082P01_exact : edge (q11EdgeS002G025082X - pinnedEdge 1) q11EdgeS002G025082Y = q11EdgeS002G025082P01 := by
  rw [q11EdgeS002G025082P01U_exact]
  exact q11EdgeS002G025082P01AtU_exact

end Li2Lean.P0.Q11Data
end
