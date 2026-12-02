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
def q11EdgeS002G017082E0U : Rat := ((751736530537768837489 : Rat) / 314254124249208805000)
def q11EdgeS002G017082E0LogArgument : Rat := ((567982437274735576930331118914270491825121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082E0AtanArgument : Rat := ((751736530537768837489 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082E0U_exact : q11EdgeS002G017082X = q11EdgeS002G017082E0U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082E0U = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751736530537768837489 : Int) * 314254124249208805000 = (751736530537768837489 : Int) * 314254124249208805000 := rfl
  have hBridge6 : q11EdgeS002G017082X = q11EdgeS002G017082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G017082E0LogArgument_exact : q11EdgeS002G017082E0U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082E0LogArgument := by
  have hBridge1 : q11EdgeS002G017082E0U = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751736530537768837489 : Int) * (751736530537768837489 : Int) * (98755654607637165478828668489528025000000 : Int) = (565107811344961859961424868914270491825121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082E0U * q11EdgeS002G017082E0U) = N3.frac (565107811344961859961424868914270491825121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0U ^ 2) = (q11EdgeS002G017082E0U * q11EdgeS002G017082E0U) := pow_two q11EdgeS002G017082E0U
  have hBridge8 : (q11EdgeS002G017082E0U ^ 2) = N3.frac (565107811344961859961424868914270491825121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((565107811344961859961424868914270491825121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (567982437274735576930331118914270491825121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082E0U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (567982437274735576930331118914270491825121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082E0LogArgument = N3.frac (567982437274735576930331118914270491825121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (567982437274735576930331118914270491825121 : Int) * 98755654607637165478828668489528025000000 = (567982437274735576930331118914270491825121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082E0U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082E0AtanArgument_exact : q11EdgeS002G017082E0U / q11EdgeS002G017082Y = q11EdgeS002G017082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G017082E0U = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751736530537768837489 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (751736530537768837489 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082E0U / q11EdgeS002G017082Y) = N3.frac (751736530537768837489) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082E0AtanArgument = N3.frac (751736530537768837489) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751736530537768837489 : Int) * 53615538137500000000 = (751736530537768837489 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082E0U / q11EdgeS002G017082Y) = q11EdgeS002G017082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082E0LogK : Int := 3
def q11EdgeS002G017082E0LogDown : Rat := ((395232617715 : Rat) / 549755813888)
def q11EdgeS002G017082E0LogUp : Rat := ((790465235431 : Rat) / 1099511627776)
def q11EdgeS002G017082E0LogY : Rat := ((-154523196173 : Rat) / 944988431603)
theorem q11EdgeS002G017082E0LogK_exact : logRed q11EdgeS002G017082E0LogArgument = q11EdgeS002G017082E0LogK := by
  have hBridge1 : q11EdgeS002G017082E0LogArgument = N3.frac (567982437274735576930331118914270491825121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (46223911629110020063702755277286232621281 : Int) * 567982437274735576930331118914270491825121 + (-265851814681237990241962934312792828669187 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082E0LogArgument.num = (567982437274735576930331118914270491825121 : Int) ∧ q11EdgeS002G017082E0LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (46223911629110020063702755277286232621281) (-265851814681237990241962934312792828669187) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 567982437274735576930331118914270491825121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (567982437274735576930331118914270491825121 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 567982437274735576930331118914270491825121 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98755654607637165478828668489528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98755654607637165478828668489528025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98755654607637165478828668489528025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395022618430548661915314673958112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (567982437274735576930331118914270491825121 : Int) * 1 * (395022618430548661915314673958112100000000 : Int) = (567982437274735576930331118914270491825121 : Int) * 98755654607637165478828668489528025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082E0LogArgument / pow2z (2 : Int)) = N3.frac (567982437274735576930331118914270491825121) (395022618430548661915314673958112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (395022618430548661915314673958112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395022618430548661915314673958112099999999 rfl
  have hInt41 : (4 : Int) * 395022618430548661915314673958112100000000 < (567982437274735576930331118914270491825121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123856838102012083129734660910363075475362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G017082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G017082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 567982437274735576930331118914270491825121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G017082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G017082E0LogDown_exact : rdn (q11EdgeS002G017082E0LogArgument / pow2z q11EdgeS002G017082E0LogK) = q11EdgeS002G017082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G017082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E0LogArgument = N3.frac (567982437274735576930331118914270491825121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790045236861097323830629347916224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (567982437274735576930331118914270491825121 : Int) * 1 * (790045236861097323830629347916224200000000 : Int) = (567982437274735576930331118914270491825121 : Int) * 98755654607637165478828668489528025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E0LogArgument / pow2z q11EdgeS002G017082E0LogK) = N3.frac (567982437274735576930331118914270491825121) (790045236861097323830629347916224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790045236861097323830629347916224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790465235430 : Int) * 790045236861097323830629347916224200000000 ≤ (567982437274735576930331118914270491825121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366921220725464958431428092539485838160896 rfl
  have hInt18 : (567982437274735576930331118914270491825121 : Int) * 1099511627776 < ((790465235430 : Int)+1) * 790045236861097323830629347916224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423124016135632365399201255376738361839103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082E0LogArgument / pow2z q11EdgeS002G017082E0LogK)) = N3.frac (790465235430) 1099511627776 := root129_rdn_cert (790465235430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082E0LogDown = N3.frac (395232617715) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790465235430 : Int) * 549755813888 = (395232617715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082E0LogArgument / pow2z q11EdgeS002G017082E0LogK)) = q11EdgeS002G017082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082E0LogUp_exact : rup (q11EdgeS002G017082E0LogArgument / pow2z q11EdgeS002G017082E0LogK) = q11EdgeS002G017082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G017082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E0LogArgument = N3.frac (567982437274735576930331118914270491825121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790045236861097323830629347916224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (567982437274735576930331118914270491825121 : Int) * 1 * (790045236861097323830629347916224200000000 : Int) = (567982437274735576930331118914270491825121 : Int) * 98755654607637165478828668489528025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E0LogArgument / pow2z q11EdgeS002G017082E0LogK) = N3.frac (567982437274735576930331118914270491825121) (790045236861097323830629347916224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790045236861097323830629347916224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790465235431 : Int)-1) * 790045236861097323830629347916224200000000 < (567982437274735576930331118914270491825121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366921220725464958431428092539485838160895 rfl
  have hInt18 : (567982437274735576930331118914270491825121 : Int) * 1099511627776 ≤ (790465235431 : Int) * 790045236861097323830629347916224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423124016135632365399201255376738361839104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082E0LogArgument / pow2z q11EdgeS002G017082E0LogK)) = N3.frac (790465235431) 1099511627776 := root129_rup_cert (790465235431 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082E0LogUp = N3.frac (790465235431) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790465235431 : Int) * 1099511627776 = (790465235431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082E0LogArgument / pow2z q11EdgeS002G017082E0LogK)) = q11EdgeS002G017082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082E0LogY_exact : logCoordinate q11EdgeS002G017082E0LogDown = q11EdgeS002G017082E0LogY := by
  have hBridge1 : q11EdgeS002G017082E0LogDown = N3.frac (395232617715) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((395232617715 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-154523196173 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082E0LogDown - (1 : Rat)) = N3.frac (-154523196173) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((395232617715 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (944988431603 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082E0LogDown + (1 : Rat)) = N3.frac (944988431603) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-154523196173 : Int) * 549755813888 * (944988431603 : Int) = (-154523196173 : Int) * 549755813888 * (944988431603 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082E0LogDown - (1 : Rat)) / (q11EdgeS002G017082E0LogDown + (1 : Rat))) = N3.frac (-154523196173) (944988431603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082E0LogDown = ((q11EdgeS002G017082E0LogDown - (1 : Rat)) / (q11EdgeS002G017082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082E0LogDown = N3.frac (-154523196173) (944988431603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt23 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-154523196173 : Int) * 944988431603 = (-154523196173 : Int) * 944988431603 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082E0LogDown = q11EdgeS002G017082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082E0LogH0 : Rat := ((1985566915117788926246001710696970310918748899485840712749711847860142155508146056439759464108920485481193608255782557080012 : Rat) / 1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785)
def q11EdgeS002G017082E0LogH1 : Rat := ((746517063936638673089796355530204158701598749791708163518527138366215010396411834242291833660727363 : Rat) / 2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865)
def q11EdgeS002G017082E0LogH2 : Rat := ((503131390638368523121515691120868924892002878857065688188443402069367673952 : Rat) / 2467528575781415957439500743545535728986771786655286762549964066353028777985)
def q11EdgeS002G017082E0LogH3 : Rat := ((80625764639970385889867797099348006752979116002399 : Rat) / 552636038258794223823538801359040965925971183046533)
def q11EdgeS002G017082E0LogH4 : Rat := ((10037931257898150877259060 : Rat) / 88407310450486283105811291)
def q11EdgeS002G017082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082E0LogP1 : Rat := ((23877418155519441845929 : Rat) / 893003135863497809149609)
def q11EdgeS002G017082E0LogP2 : Rat := ((570131097773529464350173454713292126973873041 : Rat) / 797454600662040727018093508454604568435744852881)
def q11EdgeS002G017082E0LogP3 : Rat := ((13613258625003902460351266251925756450192128907726390620171528700089 : Rat) / 712129459099975745292785207372448983834566172194887954559874189423673529)
def q11EdgeS002G017082E0LogP4 : Rat := ((325049468648449813741921399969804387251578768100993916953241087451819048686379031986587681 : Rat) / 635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161)
def q11EdgeS002G017082E0LogP5 : Rat := ((7761342084148443191260713904236443610771040545642209856425805129735798518924315805066411857782821795988451400649 : Rat) / 567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049)
def q11EdgeS002G017082E0LogP6 : Rat := ((185320810391243141029071206896596246915573131875211435048145955679846304188005569785589054314957873904507638823086307625314222108607921 : Rat) / 507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841)
theorem q11EdgeS002G017082E0LogH6_exact : hsum (q11EdgeS002G017082E0LogY ^ 2) 6 0 = q11EdgeS002G017082E0LogH6 := by
  have hBridge1 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt2 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge6 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge8 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082E0LogH5_exact : hsum (q11EdgeS002G017082E0LogY ^ 2) 5 1 = q11EdgeS002G017082E0LogH5 := by
  have hBridge1 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt2 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge6 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge8 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23877418155519441845929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 893003135863497809149609 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH6)) = q11EdgeS002G017082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 5 0 q11EdgeS002G017082E0LogH6 q11EdgeS002G017082E0LogH5 q11EdgeS002G017082E0LogH6_exact hBridge32
theorem q11EdgeS002G017082E0LogH4_exact : hsum (q11EdgeS002G017082E0LogY ^ 2) 4 2 = q11EdgeS002G017082E0LogH4 := by
  have hBridge1 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt2 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge6 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge8 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E0LogH4 = N3.frac (10037931257898150877259060) (88407310450486283105811291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9823034494498475900645699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23877418155519441845929 : Int) * (1 : Int) * (9823034494498475900645699 : Int) = (23877418155519441845929 : Int) * 893003135863497809149609 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH5) = N3.frac (23877418155519441845929) (9823034494498475900645699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9823034494498475900645699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88407310450486283105811291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9823034494498475900645699 + (23877418155519441845929 : Int) * 9) * (88407310450486283105811291 : Int) = (10037931257898150877259060 : Int) * 9 * 9823034494498475900645699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH5)) = N3.frac (10037931257898150877259060) (88407310450486283105811291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88407310450486283105811291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88407310450486283105811291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10037931257898150877259060 : Int) * 88407310450486283105811291 = (10037931257898150877259060 : Int) * 88407310450486283105811291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH5)) = q11EdgeS002G017082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 4 1 q11EdgeS002G017082E0LogH5 q11EdgeS002G017082E0LogH4 q11EdgeS002G017082E0LogH5_exact hBridge32
theorem q11EdgeS002G017082E0LogH3_exact : hsum (q11EdgeS002G017082E0LogY ^ 2) 3 3 = q11EdgeS002G017082E0LogH3 := by
  have hBridge1 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt2 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge6 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge8 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E0LogH3 = N3.frac (80625764639970385889867797099348006752979116002399) (552636038258794223823538801359040965925971183046533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E0LogH4 = N3.frac (10037931257898150877259060) (88407310450486283105811291) := rfl
  have hInt19 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88407310450486283105811291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78948005465542031974791257337005852275138740435219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23877418155519441845929 : Int) * (10037931257898150877259060 : Int) * (78948005465542031974791257337005852275138740435219 : Int) = (239679882061193416439505680334593496834339366740 : Int) * 893003135863497809149609 * 88407310450486283105811291 := rfl
  have hBridge23 : ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH4) = N3.frac (239679882061193416439505680334593496834339366740) (78948005465542031974791257337005852275138740435219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78948005465542031974791257337005852275138740435219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (552636038258794223823538801359040965925971183046533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78948005465542031974791257337005852275138740435219 + (239679882061193416439505680334593496834339366740 : Int) * 7) * (552636038258794223823538801359040965925971183046533 : Int) = (80625764639970385889867797099348006752979116002399 : Int) * 7 * 78948005465542031974791257337005852275138740435219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH4)) = N3.frac (80625764639970385889867797099348006752979116002399) (552636038258794223823538801359040965925971183046533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (552636038258794223823538801359040965925971183046533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (552636038258794223823538801359040965925971183046533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80625764639970385889867797099348006752979116002399 : Int) * 552636038258794223823538801359040965925971183046533 = (80625764639970385889867797099348006752979116002399 : Int) * 552636038258794223823538801359040965925971183046533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH4)) = q11EdgeS002G017082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 3 2 q11EdgeS002G017082E0LogH4 q11EdgeS002G017082E0LogH3 q11EdgeS002G017082E0LogH4_exact hBridge32
theorem q11EdgeS002G017082E0LogH2_exact : hsum (q11EdgeS002G017082E0LogY ^ 2) 2 4 = q11EdgeS002G017082E0LogH2 := by
  have hBridge1 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt2 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge6 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge8 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E0LogH2 = N3.frac (503131390638368523121515691120868924892002878857065688188443402069367673952) (2467528575781415957439500743545535728986771786655286762549964066353028777985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E0LogH3 = N3.frac (80625764639970385889867797099348006752979116002399) (552636038258794223823538801359040965925971183046533) := rfl
  have hInt19 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (552636038258794223823538801359040965925971183046533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (493505715156283191487900148709107145797354357331057352509992813270605755597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23877418155519441845929 : Int) * (80625764639970385889867797099348006752979116002399 : Int) * (493505715156283191487900148709107145797354357331057352509992813270605755597 : Int) = (1925135096417066326723108482352355818929704305201667135690117759752383671 : Int) * 893003135863497809149609 * 552636038258794223823538801359040965925971183046533 := rfl
  have hBridge23 : ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH3) = N3.frac (1925135096417066326723108482352355818929704305201667135690117759752383671) (493505715156283191487900148709107145797354357331057352509992813270605755597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (493505715156283191487900148709107145797354357331057352509992813270605755597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2467528575781415957439500743545535728986771786655286762549964066353028777985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 493505715156283191487900148709107145797354357331057352509992813270605755597 + (1925135096417066326723108482352355818929704305201667135690117759752383671 : Int) * 5) * (2467528575781415957439500743545535728986771786655286762549964066353028777985 : Int) = (503131390638368523121515691120868924892002878857065688188443402069367673952 : Int) * 5 * 493505715156283191487900148709107145797354357331057352509992813270605755597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH3)) = N3.frac (503131390638368523121515691120868924892002878857065688188443402069367673952) (2467528575781415957439500743545535728986771786655286762549964066353028777985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2467528575781415957439500743545535728986771786655286762549964066353028777985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2467528575781415957439500743545535728986771786655286762549964066353028777985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (503131390638368523121515691120868924892002878857065688188443402069367673952 : Int) * 2467528575781415957439500743545535728986771786655286762549964066353028777985 = (503131390638368523121515691120868924892002878857065688188443402069367673952 : Int) * 2467528575781415957439500743545535728986771786655286762549964066353028777985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH3)) = q11EdgeS002G017082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 2 3 q11EdgeS002G017082E0LogH3 q11EdgeS002G017082E0LogH2 q11EdgeS002G017082E0LogH3_exact hBridge32
theorem q11EdgeS002G017082E0LogH1_exact : hsum (q11EdgeS002G017082E0LogY ^ 2) 1 5 = q11EdgeS002G017082E0LogH1 := by
  have hBridge1 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt2 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge6 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge8 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E0LogH1 = N3.frac (746517063936638673089796355530204158701598749791708163518527138366215010396411834242291833660727363) (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E0LogH2 = N3.frac (503131390638368523121515691120868924892002878857065688188443402069367673952) (2467528575781415957439500743545535728986771786655286762549964066353028777985) := rfl
  have hInt19 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2467528575781415957439500743545535728986771786655286762549964066353028777985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23877418155519441845929 : Int) * (503131390638368523121515691120868924892002878857065688188443402069367673952 : Int) * (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 : Int) = (12013478601440325111860234969630017594363803303334321545541803916578098040167658481623427890541408 : Int) * 893003135863497809149609 * 2467528575781415957439500743545535728986771786655286762549964066353028777985 := rfl
  have hBridge23 : ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH2) = N3.frac (12013478601440325111860234969630017594363803303334321545541803916578098040167658481623427890541408) (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 + (12013478601440325111860234969630017594363803303334321545541803916578098040167658481623427890541408 : Int) * 3) * (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 : Int) = (746517063936638673089796355530204158701598749791708163518527138366215010396411834242291833660727363 : Int) * 3 * 2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH2)) = N3.frac (746517063936638673089796355530204158701598749791708163518527138366215010396411834242291833660727363) (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (746517063936638673089796355530204158701598749791708163518527138366215010396411834242291833660727363 : Int) * 2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 = (746517063936638673089796355530204158701598749791708163518527138366215010396411834242291833660727363 : Int) * 2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH2)) = q11EdgeS002G017082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 1 4 q11EdgeS002G017082E0LogH2 q11EdgeS002G017082E0LogH1 q11EdgeS002G017082E0LogH2_exact hBridge32
theorem q11EdgeS002G017082E0LogH0_exact : hsum (q11EdgeS002G017082E0LogY ^ 2) 0 6 = q11EdgeS002G017082E0LogH0 := by
  have hBridge1 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt2 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge6 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge8 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082E0LogH0 = N3.frac (1985566915117788926246001710696970310918748899485840712749711847860142155508146056439759464108920485481193608255782557080012) (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082E0LogH1 = N3.frac (746517063936638673089796355530204158701598749791708163518527138366215010396411834242291833660727363) (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865) := rfl
  have hInt19 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23877418155519441845929 : Int) * (746517063936638673089796355530204158701598749791708163518527138366215010396411834242291833660727363 : Int) * (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 : Int) = (17824900095845764224218158352634984426729361231512025894534272065201781640217026400002969787075808488917725703949520455227 : Int) * 893003135863497809149609 * 2203510756005595043933808361681722423321704839465121525918956003348910737068732527282005217310557865 := rfl
  have hBridge23 : ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH1) = N3.frac (17824900095845764224218158352634984426729361231512025894534272065201781640217026400002969787075808488917725703949520455227) (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 + (17824900095845764224218158352634984426729361231512025894534272065201781640217026400002969787075808488917725703949520455227 : Int) * 1) * (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 : Int) = (1985566915117788926246001710696970310918748899485840712749711847860142155508146056439759464108920485481193608255782557080012 : Int) * 1 * 1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH1)) = N3.frac (1985566915117788926246001710696970310918748899485840712749711847860142155508146056439759464108920485481193608255782557080012) (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1985566915117788926246001710696970310918748899485840712749711847860142155508146056439759464108920485481193608255782557080012 : Int) * 1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 = (1985566915117788926246001710696970310918748899485840712749711847860142155508146056439759464108920485481193608255782557080012 : Int) * 1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082E0LogY ^ 2) * q11EdgeS002G017082E0LogH1)) = q11EdgeS002G017082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 0 5 q11EdgeS002G017082E0LogH1 q11EdgeS002G017082E0LogH0 q11EdgeS002G017082E0LogH1_exact hBridge32
theorem q11EdgeS002G017082E0LogP0_exact : (q11EdgeS002G017082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082E0LogP0 := by
  have hBridge1 : q11EdgeS002G017082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082E0LogP1_exact : (q11EdgeS002G017082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082E0LogP1 := by
  have hBridge1 : q11EdgeS002G017082E0LogP1 = N3.frac (23877418155519441845929) (893003135863497809149609) := rfl
  have hBridge2 : q11EdgeS002G017082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt4 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge8 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge10 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23877418155519441845929 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 1 * 893003135863497809149609 := rfl
  have hBridge15 : (q11EdgeS002G017082E0LogP0 * (q11EdgeS002G017082E0LogY ^ 2)) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23877418155519441845929 : Int) * 893003135863497809149609 = (23877418155519441845929 : Int) * 893003135863497809149609 := rfl
  have hBridge19 : (q11EdgeS002G017082E0LogP0 * (q11EdgeS002G017082E0LogY ^ 2)) = q11EdgeS002G017082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 0 q11EdgeS002G017082E0LogP0 q11EdgeS002G017082E0LogP1 q11EdgeS002G017082E0LogP0_exact hBridge19
theorem q11EdgeS002G017082E0LogP2_exact : (q11EdgeS002G017082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082E0LogP2 := by
  have hBridge1 : q11EdgeS002G017082E0LogP2 = N3.frac (570131097773529464350173454713292126973873041) (797454600662040727018093508454604568435744852881) := rfl
  have hBridge2 : q11EdgeS002G017082E0LogP1 = N3.frac (23877418155519441845929) (893003135863497809149609) := rfl
  have hBridge3 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt4 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge8 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge10 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge9.trans hBridge8
  have hInt11 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (797454600662040727018093508454604568435744852881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23877418155519441845929 : Int) * (23877418155519441845929 : Int) * (797454600662040727018093508454604568435744852881 : Int) = (570131097773529464350173454713292126973873041 : Int) * 893003135863497809149609 * 893003135863497809149609 := rfl
  have hBridge15 : (q11EdgeS002G017082E0LogP1 * (q11EdgeS002G017082E0LogY ^ 2)) = N3.frac (570131097773529464350173454713292126973873041) (797454600662040727018093508454604568435744852881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (797454600662040727018093508454604568435744852881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (797454600662040727018093508454604568435744852881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (570131097773529464350173454713292126973873041 : Int) * 797454600662040727018093508454604568435744852881 = (570131097773529464350173454713292126973873041 : Int) * 797454600662040727018093508454604568435744852881 := rfl
  have hBridge19 : (q11EdgeS002G017082E0LogP1 * (q11EdgeS002G017082E0LogY ^ 2)) = q11EdgeS002G017082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 1 q11EdgeS002G017082E0LogP1 q11EdgeS002G017082E0LogP2 q11EdgeS002G017082E0LogP1_exact hBridge19
theorem q11EdgeS002G017082E0LogP3_exact : (q11EdgeS002G017082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082E0LogP3 := by
  have hBridge1 : q11EdgeS002G017082E0LogP3 = N3.frac (13613258625003902460351266251925756450192128907726390620171528700089) (712129459099975745292785207372448983834566172194887954559874189423673529) := rfl
  have hBridge2 : q11EdgeS002G017082E0LogP2 = N3.frac (570131097773529464350173454713292126973873041) (797454600662040727018093508454604568435744852881) := rfl
  have hBridge3 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt4 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge8 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge10 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge9.trans hBridge8
  have hInt11 : (797454600662040727018093508454604568435744852881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712129459099975745292785207372448983834566172194887954559874189423673529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (570131097773529464350173454713292126973873041 : Int) * (23877418155519441845929 : Int) * (712129459099975745292785207372448983834566172194887954559874189423673529 : Int) = (13613258625003902460351266251925756450192128907726390620171528700089 : Int) * 797454600662040727018093508454604568435744852881 * 893003135863497809149609 := rfl
  have hBridge15 : (q11EdgeS002G017082E0LogP2 * (q11EdgeS002G017082E0LogY ^ 2)) = N3.frac (13613258625003902460351266251925756450192128907726390620171528700089) (712129459099975745292785207372448983834566172194887954559874189423673529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712129459099975745292785207372448983834566172194887954559874189423673529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712129459099975745292785207372448983834566172194887954559874189423673529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13613258625003902460351266251925756450192128907726390620171528700089 : Int) * 712129459099975745292785207372448983834566172194887954559874189423673529 = (13613258625003902460351266251925756450192128907726390620171528700089 : Int) * 712129459099975745292785207372448983834566172194887954559874189423673529 := rfl
  have hBridge19 : (q11EdgeS002G017082E0LogP2 * (q11EdgeS002G017082E0LogY ^ 2)) = q11EdgeS002G017082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 2 q11EdgeS002G017082E0LogP2 q11EdgeS002G017082E0LogP3 q11EdgeS002G017082E0LogP2_exact hBridge19
theorem q11EdgeS002G017082E0LogP4_exact : (q11EdgeS002G017082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082E0LogP4 := by
  have hBridge1 : q11EdgeS002G017082E0LogP4 = N3.frac (325049468648449813741921399969804387251578768100993916953241087451819048686379031986587681) (635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161) := rfl
  have hBridge2 : q11EdgeS002G017082E0LogP3 = N3.frac (13613258625003902460351266251925756450192128907726390620171528700089) (712129459099975745292785207372448983834566172194887954559874189423673529) := rfl
  have hBridge3 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt4 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge8 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge10 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge9.trans hBridge8
  have hInt11 : (712129459099975745292785207372448983834566172194887954559874189423673529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13613258625003902460351266251925756450192128907726390620171528700089 : Int) * (23877418155519441845929 : Int) * (635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161 : Int) = (325049468648449813741921399969804387251578768100993916953241087451819048686379031986587681 : Int) * 712129459099975745292785207372448983834566172194887954559874189423673529 * 893003135863497809149609 := rfl
  have hBridge15 : (q11EdgeS002G017082E0LogP3 * (q11EdgeS002G017082E0LogY ^ 2)) = N3.frac (325049468648449813741921399969804387251578768100993916953241087451819048686379031986587681) (635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325049468648449813741921399969804387251578768100993916953241087451819048686379031986587681 : Int) * 635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161 = (325049468648449813741921399969804387251578768100993916953241087451819048686379031986587681 : Int) * 635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161 := rfl
  have hBridge19 : (q11EdgeS002G017082E0LogP3 * (q11EdgeS002G017082E0LogY ^ 2)) = q11EdgeS002G017082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 3 q11EdgeS002G017082E0LogP3 q11EdgeS002G017082E0LogP4 q11EdgeS002G017082E0LogP3_exact hBridge19
theorem q11EdgeS002G017082E0LogP5_exact : (q11EdgeS002G017082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082E0LogP5 := by
  have hBridge1 : q11EdgeS002G017082E0LogP5 = N3.frac (7761342084148443191260713904236443610771040545642209856425805129735798518924315805066411857782821795988451400649) (567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049) := rfl
  have hBridge2 : q11EdgeS002G017082E0LogP4 = N3.frac (325049468648449813741921399969804387251578768100993916953241087451819048686379031986587681) (635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161) := rfl
  have hBridge3 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt4 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge8 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge10 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge9.trans hBridge8
  have hInt11 : (635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (325049468648449813741921399969804387251578768100993916953241087451819048686379031986587681 : Int) * (23877418155519441845929 : Int) * (567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049 : Int) = (7761342084148443191260713904236443610771040545642209856425805129735798518924315805066411857782821795988451400649 : Int) * 635933840117054846734143827325172416543060559730193802574013276579772218490254697628284334000161 * 893003135863497809149609 := rfl
  have hBridge15 : (q11EdgeS002G017082E0LogP4 * (q11EdgeS002G017082E0LogY ^ 2)) = N3.frac (7761342084148443191260713904236443610771040545642209856425805129735798518924315805066411857782821795988451400649) (567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7761342084148443191260713904236443610771040545642209856425805129735798518924315805066411857782821795988451400649 : Int) * 567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049 = (7761342084148443191260713904236443610771040545642209856425805129735798518924315805066411857782821795988451400649 : Int) * 567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049 := rfl
  have hBridge19 : (q11EdgeS002G017082E0LogP4 * (q11EdgeS002G017082E0LogY ^ 2)) = q11EdgeS002G017082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 4 q11EdgeS002G017082E0LogP4 q11EdgeS002G017082E0LogP5 q11EdgeS002G017082E0LogP4_exact hBridge19
theorem q11EdgeS002G017082E0LogP6_exact : (q11EdgeS002G017082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082E0LogP6 := by
  have hBridge1 : q11EdgeS002G017082E0LogP6 = N3.frac (185320810391243141029071206896596246915573131875211435048145955679846304188005569785589054314957873904507638823086307625314222108607921) (507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841) := rfl
  have hBridge2 : q11EdgeS002G017082E0LogP5 = N3.frac (7761342084148443191260713904236443610771040545642209856425805129735798518924315805066411857782821795988451400649) (567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049) := rfl
  have hBridge3 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hInt4 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge8 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge10 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge9.trans hBridge8
  have hInt11 : (567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7761342084148443191260713904236443610771040545642209856425805129735798518924315805066411857782821795988451400649 : Int) * (23877418155519441845929 : Int) * (507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841 : Int) = (185320810391243141029071206896596246915573131875211435048145955679846304188005569785589054314957873904507638823086307625314222108607921 : Int) * 567890913426246222805709538916114091339688178428377687404091652466072257970542288611762336023620397400368220072679087049 * 893003135863497809149609 := rfl
  have hBridge15 : (q11EdgeS002G017082E0LogP5 * (q11EdgeS002G017082E0LogY ^ 2)) = N3.frac (185320810391243141029071206896596246915573131875211435048145955679846304188005569785589054314957873904507638823086307625314222108607921) (507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185320810391243141029071206896596246915573131875211435048145955679846304188005569785589054314957873904507638823086307625314222108607921 : Int) * 507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841 = (185320810391243141029071206896596246915573131875211435048145955679846304188005569785589054314957873904507638823086307625314222108607921 : Int) * 507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841 := rfl
  have hBridge19 : (q11EdgeS002G017082E0LogP5 * (q11EdgeS002G017082E0LogY ^ 2)) = q11EdgeS002G017082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0LogY ^ 2) 5 q11EdgeS002G017082E0LogP5 q11EdgeS002G017082E0LogP6 q11EdgeS002G017082E0LogP5_exact hBridge19
def q11EdgeS002G017082E0LogPositive : QI := ⟨((60110363701 : Rat) / 34359738368), ((120220727419 : Rat) / 68719476736)⟩
theorem q11EdgeS002G017082E0LogPositive_exact : logPos q11EdgeS002G017082E0LogArgument q11EdgeS002G017082E0LogK = q11EdgeS002G017082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082E0LogArgument q11EdgeS002G017082E0LogK q11EdgeS002G017082E0LogDown q11EdgeS002G017082E0LogUp q11EdgeS002G017082E0LogY q11EdgeS002G017082E0LogH0 q11EdgeS002G017082E0LogP6 q11EdgeS002G017082E0LogPositive
    q11EdgeS002G017082E0LogDown_exact q11EdgeS002G017082E0LogUp_exact q11EdgeS002G017082E0LogY_exact q11EdgeS002G017082E0LogH0_exact q11EdgeS002G017082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E0LogDown = N3.frac (395232617715) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G017082E0LogUp = N3.frac (790465235431) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082E0LogY = N3.frac (-154523196173) (944988431603) := rfl
  have hBridge7 : q11EdgeS002G017082E0LogH0 = N3.frac (1985566915117788926246001710696970310918748899485840712749711847860142155508146056439759464108920485481193608255782557080012) (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785) := rfl
  have hBridge8 : q11EdgeS002G017082E0LogP6 = N3.frac (185320810391243141029071206896596246915573131875211435048145955679846304188005569785589054314957873904507638823086307625314222108607921) (507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (395232617715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395232617714 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (944988431603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944988431602 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-154523196173 : Int) * 1 < (0 : Int) * 944988431603 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154523196172 rfl
  have hBridge16 : q11EdgeS002G017082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082E0LogY) = N3.frac (154523196173) (944988431603) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-154523196173) (944988431603))
  have hInt18 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-154523196173 : Int) * (1985566915117788926246001710696970310918748899485840712749711847860142155508146056439759464108920485481193608255782557080012 : Int) * (1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355 : Int) = (-306816145939364537652317950798921535910854640058978423292053866116115076563252325578777281629436072817268878230702000429306264333194076 : Int) * 944988431603 * 1967742015021943162021783552344335326492019538254328686855177575794940373867929030039756494321844676992275882551833036624785 := rfl
  have hBridge22 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0) = N3.frac (-306816145939364537652317950798921535910854640058978423292053866116115076563252325578777281629436072817268878230702000429306264333194076) (1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-306816145939364537652317950798921535910854640058978423292053866116115076563252325578777281629436072817268878230702000429306264333194076 : Int) * (1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355 : Int) = (-613632291878729075304635901597843071821709280117956846584107732232230153126504651157554563258872145634537756461404000858612528666388152 : Int) * 1 * 1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0)) = N3.frac (-613632291878729075304635901597843071821709280117956846584107732232230153126504651157554563258872145634537756461404000858612528666388152) (1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (479230439697258864286849806077922855705892211075970137662496208123081537048232579669258557503235455095940362775933232076454005891715866991955290907887717123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154523196173 : Int) * (185320810391243141029071206896596246915573131875211435048145955679846304188005569785589054314957873904507638823086307625314222108607921 : Int) * (479230439697258864286849806077922855705892211075970137662496208123081537048232579669258557503235455095940362775933232076454005891715866991955290907887717123 : Int) = (28636363939025400762575875199268612388110653225481295933797505209453454044532216133595218988271787677577231342836796354496655323655315488624686333 : Int) * 944988431603 * 507128366518024027826941002305537676276222044332528177723248462663944204478704591007421221144833738970509807412357430444354800078785221175313841 := rfl
  have hBridge32 : ((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) = N3.frac (28636363939025400762575875199268612388110653225481295933797505209453454044532216133595218988271787677577231342836796354496655323655315488624686333) (479230439697258864286849806077922855705892211075970137662496208123081537048232579669258557503235455095940362775933232076454005891715866991955290907887717123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (944988431603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-154523196173 : Int) * (-154523196173 : Int) * (893003135863497809149609 : Int) = (23877418155519441845929 : Int) * 944988431603 * 944988431603 := rfl
  have hBridge37 : (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) = N3.frac (23877418155519441845929) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082E0LogY ^ 2) = (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogY) := pow_two q11EdgeS002G017082E0LogY
  have hBridge39 : (q11EdgeS002G017082E0LogY ^ 2) = N3.frac (23877418155519441845929) (893003135863497809149609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 893003135863497809149609 - (23877418155519441845929 : Int) * 1) * (893003135863497809149609 : Int) = (869125717707978367303680 : Int) * 1 * 893003135863497809149609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2)) = N3.frac (869125717707978367303680) (893003135863497809149609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (479230439697258864286849806077922855705892211075970137662496208123081537048232579669258557503235455095940362775933232076454005891715866991955290907887717123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (893003135863497809149609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (466416615039812186526254067656455435860617418706707998644043547204530125453242563611813565073714194193647706745455811498254593371538791087794631056776232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (869125717707978367303680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (28636363939025400762575875199268612388110653225481295933797505209453454044532216133595218988271787677577231342836796354496655323655315488624686333 : Int) * 893003135863497809149609 * (466416615039812186526254067656455435860617418706707998644043547204530125453242563611813565073714194193647706745455811498254593371538791087794631056776232960 : Int) = (28636363939025400762575875199268612388110653225481295933797505209453454044532216133595218988271787677577231342836796354496655323655315488624686333 : Int) * 479230439697258864286849806077922855705892211075970137662496208123081537048232579669258557503235455095940362775933232076454005891715866991955290907887717123 * (869125717707978367303680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2))) = N3.frac (28636363939025400762575875199268612388110653225481295933797505209453454044532216133595218988271787677577231342836796354496655323655315488624686333) (466416615039812186526254067656455435860617418706707998644043547204530125453242563611813565073714194193647706745455811498254593371538791087794631056776232960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (466416615039812186526254067656455435860617418706707998644043547204530125453242563611813565073714194193647706745455811498254593371538791087794631056776232960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (233208307519906093263127033828227717930308709353353999322021773602265062726621281805906782536857097096823853372727905749127296685769395543897315528388116480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (28636363939025400762575875199268612388110653225481295933797505209453454044532216133595218988271787677577231342836796354496655323655315488624686333 : Int) * (233208307519906093263127033828227717930308709353353999322021773602265062726621281805906782536857097096823853372727905749127296685769395543897315528388116480 : Int) = (28636363939025400762575875199268612388110653225481295933797505209453454044532216133595218988271787677577231342836796354496655323655315488624686333 : Int) * 1 * 466416615039812186526254067656455435860617418706707998644043547204530125453242563611813565073714194193647706745455811498254593371538791087794631056776232960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2)))) = N3.frac (28636363939025400762575875199268612388110653225481295933797505209453454044532216133595218988271787677577231342836796354496655323655315488624686333) (233208307519906093263127033828227717930308709353353999322021773602265062726621281805906782536857097096823853372727905749127296685769395543897315528388116480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G017082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G017082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G017082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G017082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((790465235431 : Int) * 549755813888 - (395232617715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G017082E0LogUp - q11EdgeS002G017082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790465235430 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (395232617715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (790465235430 : Int) = (1 : Int) * 1099511627776 * (395232617715 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082E0LogUp - q11EdgeS002G017082E0LogDown) / q11EdgeS002G017082E0LogDown) = N3.frac (1) (790465235430) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (233208307519906093263127033828227717930308709353353999322021773602265062726621281805906782536857097096823853372727905749127296685769395543897315528388116480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10774223807419661508756468962864120568380262372124954768677405940424645897969903219432893353202797885873262025820029245609681106882546074128055977411530981376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-613632291878729075304635901597843071821709280117956846584107732232230153126504651157554563258872145634537756461404000858612528666388152 : Int) * 233208307519906093263127033828227717930308709353353999322021773602265062726621281805906782536857097096823853372727905749127296685769395543897315528388116480 - (28636363939025400762575875199268612388110653225481295933797505209453454044532216133595218988271787677577231342836796354496655323655315488624686333 : Int) * 1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355) * (10774223807419661508756468962864120568380262372124954768677405940424645897969903219432893353202797885873262025820029245609681106882546074128055977411530981376 : Int) = (-3555490708575613832329683505680974795418550116036735673683535628067366726900766585817994052071273664317401372348532407229694381842438271412999631217904095247 : Int) * 1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355 * 233208307519906093263127033828227717930308709353353999322021773602265062726621281805906782536857097096823853372727905749127296685769395543897315528388116480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2))))) = N3.frac (-3555490708575613832329683505680974795418550116036735673683535628067366726900766585817994052071273664317401372348532407229694381842438271412999631217904095247) (10774223807419661508756468962864120568380262372124954768677405940424645897969903219432893353202797885873262025820029245609681106882546074128055977411530981376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10774223807419661508756468962864120568380262372124954768677405940424645897969903219432893353202797885873262025820029245609681106882546074128055977411530981376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3555490708575613832329683505680974795418550116036735673683535628067366726900766585817994052071273664317401372348532407229694381842438271412999631217904095247 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 10774223807419661508756468962864120568380262372124954768677405940424645897969903219432893353202797885873262025820029245609681106882546074128055977411530981376) * (5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000 : Int) = (8987845352138862024516307044548765704619264220822655250716592657612326803508962862770438880941965127740740227657528135772074077238566334106892670116478858318523880658530213 : Int) * 10774223807419661508756468962864120568380262372124954768677405940424645897969903219432893353202797885873262025820029245609681106882546074128055977411530981376 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2))))) + ((q11EdgeS002G017082E0LogK : Rat) * L2.lo)) = N3.frac (8987845352138862024516307044548765704619264220822655250716592657612326803508962862770438880941965127740740227657528135772074077238566334106892670116478858318523880658530213) (5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (233208307519906093263127033828227717930308709353353999322021773602265062726621281805906782536857097096823853372727905749127296685769395543897315528388116480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-613632291878729075304635901597843071821709280117956846584107732232230153126504651157554563258872145634537756461404000858612528666388152 : Int) * 233208307519906093263127033828227717930308709353353999322021773602265062726621281805906782536857097096823853372727905749127296685769395543897315528388116480 + (28636363939025400762575875199268612388110653225481295933797505209453454044532216133595218988271787677577231342836796354496655323655315488624686333 : Int) * 1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355) * (53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880 : Int) = (-17777453529648069021818682376094819635030651656876556578245319418922386227736337160516086406635377149005440954701981155757871993434736597536242400344915390389 : Int) * 1859493440574912934308375753650615293983200479350990326316924779750516359844356700758982562305233576412704925598139334632776433947080355 * 233208307519906093263127033828227717930308709353353999322021773602265062726621281805906782536857097096823853372727905749127296685769395543897315528388116480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2))))) = N3.frac (-17777453529648069021818682376094819635030651656876556578245319418922386227736337160516086406635377149005440954701981155757871993434736597536242400344915390389) (53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790465235430 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17777453529648069021818682376094819635030651656876556578245319418922386227736337160516086406635377149005440954701981155757871993434736597536242400344915390389 : Int) * 790465235430 + (1 : Int) * 53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880) * (53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880 : Int) = (-17777453529579917866495838467905790342309083697000842260317007723931507848554935809649786846700074420614313397749800380040819221759438677933194171485957992373 : Int) * 53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880 * 790465235430 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2))))) + ((q11EdgeS002G017082E0LogUp - q11EdgeS002G017082E0LogDown) / q11EdgeS002G017082E0LogDown)) = N3.frac (-17777453529579917866495838467905790342309083697000842260317007723931507848554935809649786846700074420614313397749800380040819221759438677933194171485957992373) (53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17777453529579917866495838467905790342309083697000842260317007723931507848554935809649786846700074420614313397749800380040819221759438677933194171485957992373 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880) * (5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000 : Int) = (8987845353407072559118872086816601184109068862319866508329428956744406891883964599272757559046922941887181388268766961035645970724594349035324104862915995442959385539547227 : Int) * 53871119037098307543782344814320602841901311860624773843387029702123229489849516097164466766013989429366310129100146228048405534412730370640279887057654906880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2))))) + ((q11EdgeS002G017082E0LogUp - q11EdgeS002G017082E0LogDown) / q11EdgeS002G017082E0LogDown)) + ((q11EdgeS002G017082E0LogK : Rat) * L2.hi)) = N3.frac (8987845353407072559118872086816601184109068862319866508329428956744406891883964599272757559046922941887181388268766961035645970724594349035324104862915995442959385539547227) (5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1923531638432 : Int) * 5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000 ≤ (8987845352138862024516307044548765704619264220822655250716592657612326803508962862770438880941965127740740227657528135772074077238566334106892670116478858318523880658530213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1994919567452633359363508266009348576714484087872080455162526663944169147956673377972643654528797910802347934060037628260672442307648106320812860196254316388917315305996288 rfl
  have hInt115 : (8987845352138862024516307044548765704619264220822655250716592657612326803508962862770438880941965127740740227657528135772074077238566334106892670116478858318523880658530213 : Int) * 1099511627776 < ((1923531638432 : Int)+1) * 5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3142630694721811558676037252324143973363079375398562191950036440887834396836409440741924175176820893115184999089314085687425314498985878305983851444833683611082684694003711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2))))) + ((q11EdgeS002G017082E0LogK : Rat) * L2.lo))) = N3.frac (1923531638432) 1099511627776 := root129_rdn_cert (1923531638432 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1923531638704 : Int)-1) * 5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000 < (8987845353407072559118872086816601184109068862319866508329428956744406891883964599272757559046922941887181388268766961035645970724594349035324104862915995442959385539547227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4131027781715523419468703419633430874533653163969634338590959244467302517522276067795499012270502590220778936025687991151334154407513232921126461606808153244327580796977151 rfl
  have hInt119 : (8987845353407072559118872086816601184109068862319866508329428956744406891883964599272757559046922941887181388268766961035645970724594349035324104862915995442959385539547227 : Int) * 1099511627776 ≤ (1923531638704 : Int) * 5137550262174444918039545518333492550077563463270642647112563104832003544793082818714567829705618803917532933149351713948097756806633984626796711641088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1006522480458921498570842098700061675543910299301008308521603860364701027270806750919068817435116213696753997123663722796763602399120751705670250034279846755672419203022848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2))))) + ((q11EdgeS002G017082E0LogUp - q11EdgeS002G017082E0LogDown) / q11EdgeS002G017082E0LogDown)) + ((q11EdgeS002G017082E0LogK : Rat) * L2.hi))) = N3.frac (1923531638704) 1099511627776 := root129_rup_cert (1923531638704 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082E0LogPositive.lo = N3.frac (60110363701) (34359738368) := rfl
  have hBridge122 : q11EdgeS002G017082E0LogPositive.hi = N3.frac (120220727419) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1923531638432 : Int) * 34359738368 = (60110363701 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2))))) + ((q11EdgeS002G017082E0LogK : Rat) * L2.lo))) = q11EdgeS002G017082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1923531638704 : Int) * 68719476736 = (120220727419 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082E0LogY * q11EdgeS002G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082E0LogY) * q11EdgeS002G017082E0LogP6) / ((1 : Rat) - (q11EdgeS002G017082E0LogY ^ 2))))) + ((q11EdgeS002G017082E0LogUp - q11EdgeS002G017082E0LogDown) / q11EdgeS002G017082E0LogDown)) + ((q11EdgeS002G017082E0LogK : Rat) * L2.hi))) = q11EdgeS002G017082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082E0LogValue : QI := ⟨((60110363701 : Rat) / 34359738368), ((120220727419 : Rat) / 68719476736)⟩
theorem q11EdgeS002G017082E0LogValue_exact : logI q11EdgeS002G017082E0LogArgument = q11EdgeS002G017082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082E0LogArgument q11EdgeS002G017082E0LogK q11EdgeS002G017082E0LogPositive q11EdgeS002G017082E0LogValue q11EdgeS002G017082E0LogK_exact q11EdgeS002G017082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E0LogArgument = N3.frac (567982437274735576930331118914270491825121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (567982437274735576930331118914270491825121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567982437274735576930331118914270491825120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082E0LogPositive.lo = N3.frac (60110363701) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G017082E0LogPositive.hi = N3.frac (120220727419) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G017082E0LogValue.lo = N3.frac (60110363701) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G017082E0LogValue.hi = N3.frac (120220727419) (68719476736) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (60110363701 : Int) * 34359738368 = (60110363701 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G017082E0LogPositive.lo = q11EdgeS002G017082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (120220727419 : Int) * 68719476736 = (120220727419 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G017082E0LogPositive.hi = q11EdgeS002G017082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082E0AtanMagnitude : Rat := ((751736530537768837489 : Rat) / 53615538137500000000)
def q11EdgeS002G017082E0AtanReduced : Rat := ((53615538137500000000 : Rat) / 751736530537768837489)
def q11EdgeS002G017082E0AtanRatio : Rat := ((53615538137500000000 : Rat) / 751736530537768837489)
def q11EdgeS002G017082E0AtanDown : Rat := ((39209819675 : Rat) / 549755813888)
def q11EdgeS002G017082E0AtanUp : Rat := ((78419639351 : Rat) / 1099511627776)
def q11EdgeS002G017082E0AtanIndex : Nat := 0
theorem q11EdgeS002G017082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082E0AtanArgument = q11EdgeS002G017082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082E0AtanArgument = N3.frac (751736530537768837489) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (751736530537768837489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751736530537768837489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082E0AtanMagnitude = N3.frac (751736530537768837489) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751736530537768837489 : Int) * 53615538137500000000 = (751736530537768837489 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082E0AtanArgument = q11EdgeS002G017082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082E0AtanMagnitude = q11EdgeS002G017082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G017082E0AtanMagnitude = N3.frac (751736530537768837489) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (751736530537768837489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 698120992400268837488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (751736530537768837489 : Int) = (53615538137500000000 : Int) * 1 * (751736530537768837489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082E0AtanMagnitude) = N3.frac (53615538137500000000) (751736530537768837489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082E0AtanReduced = N3.frac (53615538137500000000) (751736530537768837489) := rfl
  have hInt14 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 751736530537768837489 = (53615538137500000000 : Int) * 751736530537768837489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082E0AtanMagnitude) = q11EdgeS002G017082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082E0AtanIndex_exact : atIdx q11EdgeS002G017082E0AtanReduced = q11EdgeS002G017082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G017082E0AtanReduced = N3.frac (53615538137500000000) (751736530537768837489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751736530537768837489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751736530537768837488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53615538137500000000 : Int) * 8 < (1 : Int) * 751736530537768837489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322812225437768837488 rfl
  have hBridge13 : q11EdgeS002G017082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082E0AtanIndex]
theorem q11EdgeS002G017082E0AtanRatio_exact : (q11EdgeS002G017082E0AtanReduced - (q11EdgeS002G017082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082E0AtanReduced * ((q11EdgeS002G017082E0AtanIndex : Rat) / 4)) = q11EdgeS002G017082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G017082E0AtanReduced = N3.frac (53615538137500000000) (751736530537768837489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 1 - (0 : Int) * 751736530537768837489) * (751736530537768837489 : Int) = (53615538137500000000 : Int) * 751736530537768837489 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082E0AtanReduced - ((q11EdgeS002G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (53615538137500000000) (751736530537768837489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751736530537768837489 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082E0AtanReduced * ((q11EdgeS002G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082E0AtanReduced * ((q11EdgeS002G017082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53615538137500000000 : Int) * 1 * (751736530537768837489 : Int) = (53615538137500000000 : Int) * 751736530537768837489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082E0AtanReduced - ((q11EdgeS002G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082E0AtanReduced * ((q11EdgeS002G017082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53615538137500000000) (751736530537768837489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082E0AtanRatio = N3.frac (53615538137500000000) (751736530537768837489) := rfl
  have hInt35 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751736530537768837489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53615538137500000000 : Int) * 751736530537768837489 = (53615538137500000000 : Int) * 751736530537768837489 := rfl
  have hBridge38 : ((q11EdgeS002G017082E0AtanReduced - ((q11EdgeS002G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082E0AtanReduced * ((q11EdgeS002G017082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082E0AtanDown_exact : rdn q11EdgeS002G017082E0AtanRatio = q11EdgeS002G017082E0AtanDown := by
  have hBridge1 : q11EdgeS002G017082E0AtanRatio = N3.frac (53615538137500000000) (751736530537768837489) := rfl
  have hInt2 : 0 < (751736530537768837489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78419639350 : Int) * 751736530537768837489 ≤ (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656738517643860407850 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 < ((78419639350 : Int)+1) * 751736530537768837489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94998012893908429638 rfl
  have hBridge5 : (rdn q11EdgeS002G017082E0AtanRatio) = N3.frac (78419639350) 1099511627776 := root129_rdn_cert (78419639350 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78419639350 : Int) * 549755813888 = (39209819675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082E0AtanRatio) = q11EdgeS002G017082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082E0AtanUp_exact : rup q11EdgeS002G017082E0AtanRatio = q11EdgeS002G017082E0AtanUp := by
  have hBridge1 : q11EdgeS002G017082E0AtanRatio = N3.frac (53615538137500000000) (751736530537768837489) := rfl
  have hInt2 : 0 < (751736530537768837489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78419639351 : Int)-1) * 751736530537768837489 < (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656738517643860407849 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 ≤ (78419639351 : Int) * 751736530537768837489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94998012893908429639 rfl
  have hBridge5 : (rup q11EdgeS002G017082E0AtanRatio) = N3.frac (78419639351) 1099511627776 := root129_rup_cert (78419639351 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082E0AtanUp = N3.frac (78419639351) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78419639351 : Int) * 1099511627776 = (78419639351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082E0AtanRatio) = q11EdgeS002G017082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082E0AtanH0 : Rat := ((1744603594533468600289100583390146880615847881548312337891905449051769933263039185746150046567012019003807913535435828857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G017082E0AtanH1 : Rat := ((1921533207085899759060671116459112923663024217690430090009524588576978676260946259899121904627551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G017082E0AtanH2 : Rat := ((19062400449055360940512851331655476905764301399226311030395299274782926637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G017082E0AtanH3 : Rat := ((9007411958687996127138623325256645524295563049039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G017082E0AtanH4 : Rat := ((3310709314309716076491359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G017082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082E0AtanP1 : Rat := ((1537409958946017105625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G017082E0AtanP2 : Rat := ((2363629381866394002147373991635102406640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G017082E0AtanP3 : Rat := ((3633867350938812591056300072657333920580104742224385842041015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G017082E0AtanP4 : Rat := ((5586743854822111799746059084204896447387802405355118173186522684889463794097900390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G017082E0AtanP5 : Rat := ((8589115640483976250925962511358894735412584797339965129167190461619709439944108148989691529178619384765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G017082E0AtanP6 : Rat := ((13204991924219063345698150772790070659260080889143937961133825873209932889251260005515114349186661251225643115103244781494140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G017082E0AtanH6_exact : hsum (-q11EdgeS002G017082E0AtanDown ^ 2) 6 0 = q11EdgeS002G017082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge8 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (-1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082E0AtanH5_exact : hsum (-q11EdgeS002G017082E0AtanDown ^ 2) 5 1 = q11EdgeS002G017082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge8 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (-1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1537409958946017105625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH6)) = q11EdgeS002G017082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E0AtanDown ^ 2) 5 0 q11EdgeS002G017082E0AtanH6 q11EdgeS002G017082E0AtanH5 q11EdgeS002G017082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_57db8ac487b7490f : q11EdgeS002G017082E0AtanH4 = N3.frac (3310709314309716076491359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanH4_exact : hsum (-q11EdgeS002G017082E0AtanDown ^ 2) 4 2 = q11EdgeS002G017082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge8 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (-1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E0AtanH4 = N3.frac (3310709314309716076491359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_57db8ac487b7490f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1537409958946017105625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1537409958946017105625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH5) = N3.frac (-1537409958946017105625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1537409958946017105625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310709314309716076491359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH5)) = N3.frac (3310709314309716076491359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310709314309716076491359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310709314309716076491359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH5)) = q11EdgeS002G017082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E0AtanDown ^ 2) 4 1 q11EdgeS002G017082E0AtanH5 q11EdgeS002G017082E0AtanH4 q11EdgeS002G017082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d7fc9602b6e014f1 : q11EdgeS002G017082E0AtanH3 = N3.frac (9007411958687996127138623325256645524295563049039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanH3_exact : hsum (-q11EdgeS002G017082E0AtanDown ^ 2) 3 3 = q11EdgeS002G017082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge8 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (-1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E0AtanH3 = N3.frac (9007411958687996127138623325256645524295563049039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7fc9602b6e014f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E0AtanH4 = N3.frac (3310709314309716076491359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_57db8ac487b7490f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1537409958946017105625 : Int) * (3310709314309716076491359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5089917470995097035239511025050808546502794375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH4) = N3.frac (-5089917470995097035239511025050808546502794375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5089917470995097035239511025050808546502794375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9007411958687996127138623325256645524295563049039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH4)) = N3.frac (9007411958687996127138623325256645524295563049039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9007411958687996127138623325256645524295563049039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9007411958687996127138623325256645524295563049039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH4)) = q11EdgeS002G017082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E0AtanDown ^ 2) 3 2 q11EdgeS002G017082E0AtanH4 q11EdgeS002G017082E0AtanH3 q11EdgeS002G017082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1eae300632c61b66 : q11EdgeS002G017082E0AtanH2 = N3.frac (19062400449055360940512851331655476905764301399226311030395299274782926637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanH2_exact : hsum (-q11EdgeS002G017082E0AtanDown ^ 2) 2 4 = q11EdgeS002G017082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge8 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (-1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E0AtanH2 = N3.frac (19062400449055360940512851331655476905764301399226311030395299274782926637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1eae300632c61b66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E0AtanH3 = N3.frac (9007411958687996127138623325256645524295563049039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7fc9602b6e014f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1537409958946017105625 : Int) * (9007411958687996127138623325256645524295563049039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13848084849616375651258383715287529686034534326000100103043574717744375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH3) = N3.frac (-13848084849616375651258383715287529686034534326000100103043574717744375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13848084849616375651258383715287529686034534326000100103043574717744375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19062400449055360940512851331655476905764301399226311030395299274782926637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH3)) = N3.frac (19062400449055360940512851331655476905764301399226311030395299274782926637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19062400449055360940512851331655476905764301399226311030395299274782926637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19062400449055360940512851331655476905764301399226311030395299274782926637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH3)) = q11EdgeS002G017082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E0AtanDown ^ 2) 2 3 q11EdgeS002G017082E0AtanH3 q11EdgeS002G017082E0AtanH2 q11EdgeS002G017082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16fe9cc422ea079b : q11EdgeS002G017082E0AtanH1 = N3.frac (1921533207085899759060671116459112923663024217690430090009524588576978676260946259899121904627551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanH1_exact : hsum (-q11EdgeS002G017082E0AtanDown ^ 2) 1 5 = q11EdgeS002G017082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge8 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (-1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E0AtanH1 = N3.frac (1921533207085899759060671116459112923663024217690430090009524588576978676260946259899121904627551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_16fe9cc422ea079b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E0AtanH2 = N3.frac (19062400449055360940512851331655476905764301399226311030395299274782926637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1eae300632c61b66
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1537409958946017105625 : Int) * (19062400449055360940512851331655476905764301399226311030395299274782926637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-5861344858358948100461751217318867248009941154830807872376237231352404423928611410660291006625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH2) = N3.frac (-5861344858358948100461751217318867248009941154830807872376237231352404423928611410660291006625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-5861344858358948100461751217318867248009941154830807872376237231352404423928611410660291006625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1921533207085899759060671116459112923663024217690430090009524588576978676260946259899121904627551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH2)) = N3.frac (1921533207085899759060671116459112923663024217690430090009524588576978676260946259899121904627551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1921533207085899759060671116459112923663024217690430090009524588576978676260946259899121904627551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1921533207085899759060671116459112923663024217690430090009524588576978676260946259899121904627551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH2)) = q11EdgeS002G017082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E0AtanDown ^ 2) 1 4 q11EdgeS002G017082E0AtanH2 q11EdgeS002G017082E0AtanH1 q11EdgeS002G017082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1d774e03f4da8835 : q11EdgeS002G017082E0AtanH0 = N3.frac (1744603594533468600289100583390146880615847881548312337891905449051769933263039185746150046567012019003807913535435828857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanH0_exact : hsum (-q11EdgeS002G017082E0AtanDown ^ 2) 0 6 = q11EdgeS002G017082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge8 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (-1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082E0AtanH0 = N3.frac (1744603594533468600289100583390146880615847881548312337891905449051769933263039185746150046567012019003807913535435828857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d774e03f4da8835
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082E0AtanH1 = N3.frac (1921533207085899759060671116459112923663024217690430090009524588576978676260946259899121904627551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_16fe9cc422ea079b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1537409958946017105625 : Int) * (1921533207085899759060671116459112923663024217690430090009524588576978676260946259899121904627551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2954184289019341733899403131422678867048714575371152724937260013336318746405099291295490369643759497247651090652074375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH1) = N3.frac (-2954184289019341733899403131422678867048714575371152724937260013336318746405099291295490369643759497247651090652074375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2954184289019341733899403131422678867048714575371152724937260013336318746405099291295490369643759497247651090652074375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744603594533468600289100583390146880615847881548312337891905449051769933263039185746150046567012019003807913535435828857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH1)) = N3.frac (1744603594533468600289100583390146880615847881548312337891905449051769933263039185746150046567012019003807913535435828857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744603594533468600289100583390146880615847881548312337891905449051769933263039185746150046567012019003807913535435828857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744603594533468600289100583390146880615847881548312337891905449051769933263039185746150046567012019003807913535435828857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082E0AtanDown ^ 2)) * q11EdgeS002G017082E0AtanH1)) = q11EdgeS002G017082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082E0AtanDown ^ 2) 0 5 q11EdgeS002G017082E0AtanH1 q11EdgeS002G017082E0AtanH0 q11EdgeS002G017082E0AtanH1_exact hBridge33
theorem q11EdgeS002G017082E0AtanP0_exact : (q11EdgeS002G017082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G017082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_773aac9a3c2fdeb5 : q11EdgeS002G017082E0AtanP1 = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanP1_exact : (q11EdgeS002G017082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G017082E0AtanP1 = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_773aac9a3c2fdeb5
  have hBridge2 : q11EdgeS002G017082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge10 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1537409958946017105625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E0AtanP0 * (q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1537409958946017105625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1537409958946017105625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E0AtanP0 * (q11EdgeS002G017082E0AtanDown ^ 2)) = q11EdgeS002G017082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0AtanDown ^ 2) 0 q11EdgeS002G017082E0AtanP0 q11EdgeS002G017082E0AtanP1 q11EdgeS002G017082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f78bf9cc82b19e74 : q11EdgeS002G017082E0AtanP2 = N3.frac (2363629381866394002147373991635102406640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanP2_exact : (q11EdgeS002G017082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G017082E0AtanP2 = N3.frac (2363629381866394002147373991635102406640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f78bf9cc82b19e74
  have hBridge2 : q11EdgeS002G017082E0AtanP1 = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_773aac9a3c2fdeb5
  have hBridge3 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge10 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1537409958946017105625 : Int) * (1537409958946017105625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2363629381866394002147373991635102406640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E0AtanP1 * (q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (2363629381866394002147373991635102406640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2363629381866394002147373991635102406640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2363629381866394002147373991635102406640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E0AtanP1 * (q11EdgeS002G017082E0AtanDown ^ 2)) = q11EdgeS002G017082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0AtanDown ^ 2) 1 q11EdgeS002G017082E0AtanP1 q11EdgeS002G017082E0AtanP2 q11EdgeS002G017082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9931db1ab36d3d96 : q11EdgeS002G017082E0AtanP3 = N3.frac (3633867350938812591056300072657333920580104742224385842041015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanP3_exact : (q11EdgeS002G017082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G017082E0AtanP3 = N3.frac (3633867350938812591056300072657333920580104742224385842041015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9931db1ab36d3d96
  have hBridge2 : q11EdgeS002G017082E0AtanP2 = N3.frac (2363629381866394002147373991635102406640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f78bf9cc82b19e74
  have hBridge3 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge10 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2363629381866394002147373991635102406640625 : Int) * (1537409958946017105625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3633867350938812591056300072657333920580104742224385842041015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E0AtanP2 * (q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (3633867350938812591056300072657333920580104742224385842041015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3633867350938812591056300072657333920580104742224385842041015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3633867350938812591056300072657333920580104742224385842041015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E0AtanP2 * (q11EdgeS002G017082E0AtanDown ^ 2)) = q11EdgeS002G017082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0AtanDown ^ 2) 2 q11EdgeS002G017082E0AtanP2 q11EdgeS002G017082E0AtanP3 q11EdgeS002G017082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5f7311a16a490751 : q11EdgeS002G017082E0AtanP4 = N3.frac (5586743854822111799746059084204896447387802405355118173186522684889463794097900390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanP4_exact : (q11EdgeS002G017082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G017082E0AtanP4 = N3.frac (5586743854822111799746059084204896447387802405355118173186522684889463794097900390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f7311a16a490751
  have hBridge2 : q11EdgeS002G017082E0AtanP3 = N3.frac (3633867350938812591056300072657333920580104742224385842041015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9931db1ab36d3d96
  have hBridge3 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge10 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3633867350938812591056300072657333920580104742224385842041015625 : Int) * (1537409958946017105625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5586743854822111799746059084204896447387802405355118173186522684889463794097900390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E0AtanP3 * (q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (5586743854822111799746059084204896447387802405355118173186522684889463794097900390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5586743854822111799746059084204896447387802405355118173186522684889463794097900390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5586743854822111799746059084204896447387802405355118173186522684889463794097900390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E0AtanP3 * (q11EdgeS002G017082E0AtanDown ^ 2)) = q11EdgeS002G017082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0AtanDown ^ 2) 3 q11EdgeS002G017082E0AtanP3 q11EdgeS002G017082E0AtanP4 q11EdgeS002G017082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6a72ef575a3ab609 : q11EdgeS002G017082E0AtanP5 = N3.frac (8589115640483976250925962511358894735412584797339965129167190461619709439944108148989691529178619384765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanP5_exact : (q11EdgeS002G017082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G017082E0AtanP5 = N3.frac (8589115640483976250925962511358894735412584797339965129167190461619709439944108148989691529178619384765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6a72ef575a3ab609
  have hBridge2 : q11EdgeS002G017082E0AtanP4 = N3.frac (5586743854822111799746059084204896447387802405355118173186522684889463794097900390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f7311a16a490751
  have hBridge3 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge10 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5586743854822111799746059084204896447387802405355118173186522684889463794097900390625 : Int) * (1537409958946017105625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (8589115640483976250925962511358894735412584797339965129167190461619709439944108148989691529178619384765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E0AtanP4 * (q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (8589115640483976250925962511358894735412584797339965129167190461619709439944108148989691529178619384765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8589115640483976250925962511358894735412584797339965129167190461619709439944108148989691529178619384765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (8589115640483976250925962511358894735412584797339965129167190461619709439944108148989691529178619384765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E0AtanP4 * (q11EdgeS002G017082E0AtanDown ^ 2)) = q11EdgeS002G017082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0AtanDown ^ 2) 4 q11EdgeS002G017082E0AtanP4 q11EdgeS002G017082E0AtanP5 q11EdgeS002G017082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0c1f67052da725da : q11EdgeS002G017082E0AtanP6 = N3.frac (13204991924219063345698150772790070659260080889143937961133825873209932889251260005515114349186661251225643115103244781494140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanP6_exact : (q11EdgeS002G017082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G017082E0AtanP6 = N3.frac (13204991924219063345698150772790070659260080889143937961133825873209932889251260005515114349186661251225643115103244781494140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c1f67052da725da
  have hBridge2 : q11EdgeS002G017082E0AtanP5 = N3.frac (8589115640483976250925962511358894735412584797339965129167190461619709439944108148989691529178619384765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6a72ef575a3ab609
  have hBridge3 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39209819675 : Int) * (39209819675 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1537409958946017105625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082E0AtanDown ^ 2) = (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanDown) := pow_two q11EdgeS002G017082E0AtanDown
  have hBridge10 : (q11EdgeS002G017082E0AtanDown ^ 2) = N3.frac (1537409958946017105625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8589115640483976250925962511358894735412584797339965129167190461619709439944108148989691529178619384765625 : Int) * (1537409958946017105625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13204991924219063345698150772790070659260080889143937961133825873209932889251260005515114349186661251225643115103244781494140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082E0AtanP5 * (q11EdgeS002G017082E0AtanDown ^ 2)) = N3.frac (13204991924219063345698150772790070659260080889143937961133825873209932889251260005515114349186661251225643115103244781494140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13204991924219063345698150772790070659260080889143937961133825873209932889251260005515114349186661251225643115103244781494140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (13204991924219063345698150772790070659260080889143937961133825873209932889251260005515114349186661251225643115103244781494140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082E0AtanP5 * (q11EdgeS002G017082E0AtanDown ^ 2)) = q11EdgeS002G017082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082E0AtanDown ^ 2) 5 q11EdgeS002G017082E0AtanP5 q11EdgeS002G017082E0AtanP6 q11EdgeS002G017082E0AtanP5_exact hBridge19
def q11EdgeS002G017082E0AtanSeries : QI := ⟨((20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525 : Rat) / (693 * 2 ^ 507)), ((20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS002G017082E0AtanShifted : QI := ⟨((20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525 : Rat) / (693 * 2 ^ 507)), ((20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS002G017082E0AtanPositive : QI := ⟨((41525512845001099427569742039869918405905372490360647776898761711473635145112130404337993302275208607149325490762328592256939819003838368539132112860923941492903338589517 : Rat) / (66089630126953125 * 2 ^ 507)), ((41525512845026289653954366257146618456221663899847149850728406608161294687239755318396339517801461692398643176226227026112187633014508594945493416687796761729778135319219 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS002G017082E0AtanValue : QI := ⟨((1648821752439 : Rat) / 1099511627776), ((1648821752441 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_af7ce3dd256385d9 : q11EdgeS002G017082E0AtanSeries.lo = N3.frac (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1232be6bd46b4030 : q11EdgeS002G017082E0AtanSeries.hi = N3.frac (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanSeries_exact : atser q11EdgeS002G017082E0AtanRatio = q11EdgeS002G017082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082E0AtanRatio q11EdgeS002G017082E0AtanDown q11EdgeS002G017082E0AtanUp q11EdgeS002G017082E0AtanH0 q11EdgeS002G017082E0AtanP6 q11EdgeS002G017082E0AtanSeries
    q11EdgeS002G017082E0AtanDown_exact q11EdgeS002G017082E0AtanUp_exact q11EdgeS002G017082E0AtanH0_exact q11EdgeS002G017082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E0AtanDown = N3.frac (39209819675) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G017082E0AtanUp = N3.frac (78419639351) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082E0AtanH0 = N3.frac (1744603594533468600289100583390146880615847881548312337891905449051769933263039185746150046567012019003807913535435828857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d774e03f4da8835
  have hBridge7 : q11EdgeS002G017082E0AtanP6 = N3.frac (13204991924219063345698150772790070659260080889143937961133825873209932889251260005515114349186661251225643115103244781494140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c1f67052da725da
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (39209819675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39209819675 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (39209819675 : Int) * (1744603594533468600289100583390146880615847881548312337891905449051769933263039185746150046567012019003807913535435828857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (68405592346014119569610286742664959360711148382740086569319282299469798822830550815565373651385394068696981428062430572017131361475 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanH0) = N3.frac (68405592346014119569610286742664959360711148382740086569319282299469798822830550815565373651385394068696981428062430572017131361475) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39209819675 : Int) * (13204991924219063345698150772790070659260080889143937961133825873209932889251260005515114349186661251225643115103244781494140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (517765352158460738982226678782060567180096140589247472575444471031410882006393650582787139118613970575867339279103496889770030975341796875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanP6) = N3.frac (517765352158460738982226678782060567180096140589247472575444471031410882006393650582787139118613970575867339279103496889770030975341796875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (517765352158460738982226678782060567180096140589247472575444471031410882006393650582787139118613970575867339279103496889770030975341796875 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (39828104012189287614017436829389274398468933891480574813495728540877760154337973121752856855277997736605179944546422837674617767333984375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanP6) / (13 : Rat)) = N3.frac (39828104012189287614017436829389274398468933891480574813495728540877760154337973121752856855277997736605179944546422837674617767333984375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((68405592346014119569610286742664959360711148382740086569319282299469798822830550815565373651385394068696981428062430572017131361475 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (39828104012189287614017436829389274398468933891480574813495728540877760154337973121752856855277997736605179944546422837674617767333984375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanH0) - ((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanP6) / (13 : Rat))) = N3.frac (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((68405592346014119569610286742664959360711148382740086569319282299469798822830550815565373651385394068696981428062430572017131361475 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (39828104012189287614017436829389274398468933891480574813495728540877760154337973121752856855277997736605179944546422837674617767333984375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (20674321698282358514669283320963004309455190232377212175103622998912795103246682860403133389412690127785376345526586581311191743935126847810773869443914275 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanH0) + ((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanP6) / (13 : Rat))) = N3.frac (20674321698282358514669283320963004309455190232377212175103622998912795103246682860403133389412690127785376345526586581311191743935126847810773869443914275) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((78419639351 : Int) * 549755813888 - (39209819675 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G017082E0AtanUp - q11EdgeS002G017082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((20674321698282358514669283320963004309455190232377212175103622998912795103246682860403133389412690127785376345526586581311191743935126847810773869443914275 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanH0) + ((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G017082E0AtanUp - q11EdgeS002G017082E0AtanDown)) = N3.frac (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082E0AtanSeries.lo = N3.frac (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af7ce3dd256385d9
  have hBridge52 : q11EdgeS002G017082E0AtanSeries.hi = N3.frac (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1232be6bd46b4030
  have hInt53 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanH0) - ((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanP6) / (13 : Rat))) = q11EdgeS002G017082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanH0) + ((q11EdgeS002G017082E0AtanDown * q11EdgeS002G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G017082E0AtanUp - q11EdgeS002G017082E0AtanDown)) = q11EdgeS002G017082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2d9144261debe079 : q11EdgeS002G017082E0AtanShifted.lo = N3.frac (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bc01d8118f47cb8 : q11EdgeS002G017082E0AtanShifted.hi = N3.frac (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanShifted_exact : atanS q11EdgeS002G017082E0AtanReduced = q11EdgeS002G017082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082E0AtanReduced q11EdgeS002G017082E0AtanRatio q11EdgeS002G017082E0AtanIndex q11EdgeS002G017082E0AtanSeries q11EdgeS002G017082E0AtanShifted
    q11EdgeS002G017082E0AtanIndex_exact q11EdgeS002G017082E0AtanRatio_exact q11EdgeS002G017082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E0AtanSeries.lo = N3.frac (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af7ce3dd256385d9
  have hBridge5 : q11EdgeS002G017082E0AtanSeries.hi = N3.frac (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1232be6bd46b4030
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082E0AtanSeries.lo) = N3.frac (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082E0AtanSeries.hi) = N3.frac (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082E0AtanShifted.lo = N3.frac (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d9144261debe079
  have hBridge17 : q11EdgeS002G017082E0AtanShifted.hi = N3.frac (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bc01d8118f47cb8
  have hInt18 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082E0AtanSeries.lo) = q11EdgeS002G017082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082E0AtanSeries.hi) = q11EdgeS002G017082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d5fbbcb0a2f4f062 : q11EdgeS002G017082E0AtanPositive.lo = N3.frac (41525512845001099427569742039869918405905372490360647776898761711473635145112130404337993302275208607149325490762328592256939819003838368539132112860923941492903338589517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60f75bc09731e5d0 : q11EdgeS002G017082E0AtanPositive.hi = N3.frac (41525512845026289653954366257146618456221663899847149850728406608161294687239755318396339517801461692398643176226227026112187633014508594945493416687796761729778135319219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082E0AtanPositive_exact : atanP q11EdgeS002G017082E0AtanMagnitude = q11EdgeS002G017082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082E0AtanMagnitude q11EdgeS002G017082E0AtanReduced q11EdgeS002G017082E0AtanShifted q11EdgeS002G017082E0AtanPositive
    q11EdgeS002G017082E0AtanReduced_exact q11EdgeS002G017082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E0AtanMagnitude = N3.frac (751736530537768837489) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (751736530537768837489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 698120992400268837488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082E0AtanShifted.lo = N3.frac (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d9144261debe079
  have hBridge24 : q11EdgeS002G017082E0AtanShifted.hi = N3.frac (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bc01d8118f47cb8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (20674321698546441979680145456747604758704050614443103106850061598466676423195460035086006628517105670927832392403266276534230658689343821339307412134009379 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (41525512845001099427569742039869918405905372490360647776898761711473635145112130404337993302275208607149325490762328592256939819003838368539132112860923941492903338589517 : Int) * 100000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082E0AtanShifted.hi) = N3.frac (41525512845001099427569742039869918405905372490360647776898761711473635145112130404337993302275208607149325490762328592256939819003838368539132112860923941492903338589517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (20674321698282303312917122426610371281287744698842895897161249406836103598166925203827559476981943378325774930221723646531788602593073830790548344541570525 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (41525512845026289653954366257146618456221663899847149850728406608161294687239755318396339517801461692398643176226227026112187633014508594945493416687796761729778135319219 : Int) * 200000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082E0AtanShifted.lo) = N3.frac (41525512845026289653954366257146618456221663899847149850728406608161294687239755318396339517801461692398643176226227026112187633014508594945493416687796761729778135319219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082E0AtanPositive.lo = N3.frac (41525512845001099427569742039869918405905372490360647776898761711473635145112130404337993302275208607149325490762328592256939819003838368539132112860923941492903338589517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5fbbcb0a2f4f062
  have hBridge46 : q11EdgeS002G017082E0AtanPositive.hi = N3.frac (41525512845026289653954366257146618456221663899847149850728406608161294687239755318396339517801461692398643176226227026112187633014508594945493416687796761729778135319219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60f75bc09731e5d0
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (41525512845001099427569742039869918405905372490360647776898761711473635145112130404337993302275208607149325490762328592256939819003838368539132112860923941492903338589517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (41525512845001099427569742039869918405905372490360647776898761711473635145112130404337993302275208607149325490762328592256939819003838368539132112860923941492903338589517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082E0AtanShifted.hi) = q11EdgeS002G017082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (41525512845026289653954366257146618456221663899847149850728406608161294687239755318396339517801461692398643176226227026112187633014508594945493416687796761729778135319219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (41525512845026289653954366257146618456221663899847149850728406608161294687239755318396339517801461692398643176226227026112187633014508594945493416687796761729778135319219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082E0AtanShifted.lo) = q11EdgeS002G017082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082E0AtanValue_exact : atanI q11EdgeS002G017082E0AtanArgument = q11EdgeS002G017082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082E0AtanArgument q11EdgeS002G017082E0AtanMagnitude q11EdgeS002G017082E0AtanPositive q11EdgeS002G017082E0AtanValue
    q11EdgeS002G017082E0AtanMagnitude_exact q11EdgeS002G017082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E0AtanArgument = N3.frac (751736530537768837489) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (751736530537768837489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751736530537768837489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082E0AtanPositive.lo = N3.frac (41525512845001099427569742039869918405905372490360647776898761711473635145112130404337993302275208607149325490762328592256939819003838368539132112860923941492903338589517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5fbbcb0a2f4f062
  have hBridge10 : q11EdgeS002G017082E0AtanPositive.hi = N3.frac (41525512845026289653954366257146618456221663899847149850728406608161294687239755318396339517801461692398643176226227026112187633014508594945493416687796761729778135319219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_60f75bc09731e5d0
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1648821752439 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (41525512845001099427569742039869918405905372490360647776898761711473635145112130404337993302275208607149325490762328592256939819003838368539132112860923941492903338589517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23664414062114329807158167982303650200696706254807817679803890634346392846593729731064304318573566616042656749675192565066784646602401135838172046806337364784712559624192 rfl
  have hInt13 : (41525512845001099427569742039869918405905372490360647776898761711473635145112130404337993302275208607149325490762328592256939819003838368539132112860923941492903338589517 : Int) * 1099511627776 < ((1648821752439 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4026744278608647682089152084853652197815658709887542416777175260314504625433119225650858938040832564933472060144132742664997076863157670142744330384062635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS002G017082E0AtanPositive.lo) = N3.frac (1648821752439) 1099511627776 := root129_rdn_cert (1648821752439 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1648821752441 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (41525512845026289653954366257146618456221663899847149850728406608161294687239755318396339517801461692398643176226227026112187633014508594945493416687796761729778135319219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23670202537595468913885222036113019098253604786945048064322718556129210967631234446188995286578550572822268630776458400072722591933618341719888339993979016168480067026943 rfl
  have hInt17 : (41525512845026289653954366257146618456221663899847149850728406608161294687239755318396339517801461692398643176226227026112187633014508594945493416687796761729778135319219 : Int) * 1099511627776 ≤ (1648821752441 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4020955803127508575362098031044283300258760177750312032258347338531686504395614510526167970035848608153860179042866907659059131531940464261028037196420983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS002G017082E0AtanPositive.hi) = N3.frac (1648821752441) 1099511627776 := root129_rup_cert (1648821752441 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082E0AtanValue.lo = N3.frac (1648821752439) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G017082E0AtanValue.hi = N3.frac (1648821752441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648821752439 : Int) * 1099511627776 = (1648821752439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082E0AtanPositive.lo) = q11EdgeS002G017082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648821752441 : Int) * 1099511627776 = (1648821752441 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082E0AtanPositive.hi) = q11EdgeS002G017082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082E0 : EV := ⟨⟨((-6024618893 : Rat) / 137438953472), ((-24098475409 : Rat) / 549755813888)⟩, ⟨((60110363701 : Rat) / 68719476736), ((120220727419 : Rat) / 137438953472)⟩, ⟨((1648821752439 : Rat) / 1099511627776), ((1648821752441 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G017082E0AtU_exact : edge q11EdgeS002G017082E0U q11EdgeS002G017082Y = q11EdgeS002G017082E0 := by
  refine q11Edge082_exact q11EdgeS002G017082E0U q11EdgeS002G017082Y q11EdgeS002G017082E0LogArgument q11EdgeS002G017082E0AtanArgument q11EdgeS002G017082E0LogValue q11EdgeS002G017082E0AtanValue q11EdgeS002G017082E0
    q11EdgeS002G017082E0LogArgument_exact q11EdgeS002G017082E0AtanArgument_exact q11EdgeS002G017082E0LogValue_exact q11EdgeS002G017082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082E0U = N3.frac (751736530537768837489) (314254124249208805000) := rfl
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
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (751736530537768837489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751736530537768837489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082E0LogValue.lo = N3.frac (60110363701) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G017082E0LogValue.hi = N3.frac (120220727419) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (60110363701 : Int) * (68719476736 : Int) = (60110363701 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.lo) = N3.frac (60110363701) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (120220727419 : Int) * (137438953472 : Int) = (120220727419 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.hi) = N3.frac (120220727419) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082E0AtanValue.lo = N3.frac (1648821752439) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G017082E0AtanValue.hi = N3.frac (1648821752441) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((60110363701 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-8609113035 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.lo) - (1 : Rat)) = N3.frac (-8609113035) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4319075796107111588320772096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751736530537768837489 : Int) * (-8609113035 : Int) * (4319075796107111588320772096000 : Int) = (-1294356952787676251728669313823 : Int) * 314254124249208805000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1294356952787676251728669313823) (4319075796107111588320772096000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (1648821752439 : Int) * (2159537898053555794160386048 : Int) = (552515409686454925889765625 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082E0AtanValue.lo) = N3.frac (552515409686454925889765625) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4319075796107111588320772096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4319075796107111588320772096000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1294356952787676251728669313823 : Int) * 2159537898053555794160386048 + (552515409686454925889765625 : Int) * 4319075796107111588320772096000) * (4319075796107111588320772096000 : Int) = (-189326133414766399949138063823 : Int) * 4319075796107111588320772096000 * 2159537898053555794160386048 := rfl
  have hBridge57 : ((q11EdgeS002G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E0AtanValue.lo)) = N3.frac (-189326133414766399949138063823) (4319075796107111588320772096000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((120220727419 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-17218226053 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.hi) - (1 : Rat)) = N3.frac (-17218226053) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751736530537768837489 : Int) * (-17218226053 : Int) * (43190757961071115883207720960000 : Int) = (-12943569515097241498144622900917 : Int) * 314254124249208805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.hi) - (1 : Rat))) = N3.frac (-12943569515097241498144622900917) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (1648821752441 : Int) * (2159537898053555794160386048 : Int) = (552515409687125120116484375 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082E0AtanValue.hi) = N3.frac (552515409687125120116484375) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12943569515097241498144622900917 : Int) * 2159537898053555794160386048 + (552515409687125120116484375 : Int) * 43190757961071115883207720960000) * (43190757961071115883207720960000 : Int) = (-1893261321354739095814935400917 : Int) * 43190757961071115883207720960000 * 2159537898053555794160386048 := rfl
  have hBridge77 : ((q11EdgeS002G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E0AtanValue.hi)) = N3.frac (-1893261321354739095814935400917) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4319075796107111588320772096000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-48196951144 : Int) * 4319075796107111588320772096000 ≤ (-189326133414766399949138063823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 801412850384257549082770276352 rfl
  have hInt80 : (-189326133414766399949138063823 : Int) * 1099511627776 < ((-48196951144 : Int)+1) * 4319075796107111588320772096000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3517662945722854039238001819647 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E0AtanValue.lo))) = N3.frac (-48196951144) 1099511627776 := root129_rdn_cert (-48196951144 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43190757961071115883207720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-48196950818 : Int)-1) * 43190757961071115883207720960000 < (-1893261321354739095814935400917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36987476013146223155657633169407 rfl
  have hInt84 : (-1893261321354739095814935400917 : Int) * 1099511627776 ≤ (-48196950818 : Int) * 43190757961071115883207720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6203281947924892727550087790592 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E0AtanValue.hi))) = N3.frac (-48196950818) 1099511627776 := root129_rup_cert (-48196950818 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082E0.g.lo = N3.frac (-6024618893) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-48196951144 : Int) * 137438953472 = (-6024618893 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E0AtanValue.lo))) = q11EdgeS002G017082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082E0.g.hi = N3.frac (-24098475409) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-48196950818 : Int) * 549755813888 = (-24098475409 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082E0AtanValue.hi))) = q11EdgeS002G017082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082E0.l.lo = N3.frac (60110363701) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (60110363701 : Int) * 68719476736 = (60110363701 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.lo) = q11EdgeS002G017082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082E0.l.hi = N3.frac (120220727419) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (120220727419 : Int) * 137438953472 = (120220727419 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082E0LogValue.hi) = q11EdgeS002G017082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082E0.a.lo = N3.frac (1648821752439) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1648821752439 : Int) * 1099511627776 = (1648821752439 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G017082E0AtanValue.lo = q11EdgeS002G017082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082E0.a.hi = N3.frac (1648821752441) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1648821752441 : Int) * 1099511627776 = (1648821752441 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G017082E0AtanValue.hi = q11EdgeS002G017082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082E0_exact : edge (q11EdgeS002G017082X) q11EdgeS002G017082Y = q11EdgeS002G017082E0 := by
  rw [q11EdgeS002G017082E0U_exact]
  exact q11EdgeS002G017082E0AtU_exact

end Li2Lean.P0.Q11Data
end
