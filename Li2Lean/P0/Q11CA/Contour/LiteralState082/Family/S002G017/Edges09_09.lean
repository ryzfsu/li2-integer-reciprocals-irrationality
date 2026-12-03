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
def q11EdgeS002G017082F00U : Rat := ((908863592662373239989 : Rat) / 314254124249208805000)
def q11EdgeS002G017082F00LogArgument : Rat := ((828907655996930025689805720029525388720121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082F00AtanArgument : Rat := ((908863592662373239989 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082F00U_exact : q11EdgeS002G017082X + frequencyEdge 0 = q11EdgeS002G017082F00U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 2 + (1 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (908863592662373239989 : Int) * 314254124249208805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G017082X + frequencyEdge 0) = N3.frac (908863592662373239989) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082F00U = N3.frac (908863592662373239989) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908863592662373239989 : Int) * 314254124249208805000 = (908863592662373239989 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X + frequencyEdge 0) = q11EdgeS002G017082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082F00LogArgument_exact : q11EdgeS002G017082F00U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082F00LogArgument := by
  have hBridge1 : q11EdgeS002G017082F00U = N3.frac (908863592662373239989) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908863592662373239989 : Int) * (908863592662373239989 : Int) * (98755654607637165478828668489528025000000 : Int) = (826033030067156308720899470029525388720121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082F00U * q11EdgeS002G017082F00U) = N3.frac (826033030067156308720899470029525388720121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00U ^ 2) = (q11EdgeS002G017082F00U * q11EdgeS002G017082F00U) := pow_two q11EdgeS002G017082F00U
  have hBridge8 : (q11EdgeS002G017082F00U ^ 2) = N3.frac (826033030067156308720899470029525388720121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((826033030067156308720899470029525388720121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (828907655996930025689805720029525388720121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082F00U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (828907655996930025689805720029525388720121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082F00LogArgument = N3.frac (828907655996930025689805720029525388720121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (828907655996930025689805720029525388720121 : Int) * 98755654607637165478828668489528025000000 = (828907655996930025689805720029525388720121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082F00U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082F00AtanArgument_exact : q11EdgeS002G017082F00U / q11EdgeS002G017082Y = q11EdgeS002G017082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G017082F00U = N3.frac (908863592662373239989) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908863592662373239989 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (908863592662373239989 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082F00U / q11EdgeS002G017082Y) = N3.frac (908863592662373239989) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082F00AtanArgument = N3.frac (908863592662373239989) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908863592662373239989 : Int) * 53615538137500000000 = (908863592662373239989 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082F00U / q11EdgeS002G017082Y) = q11EdgeS002G017082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082F00LogK : Int := 3
def q11EdgeS002G017082F00LogDown : Rat := ((1153596735475 : Rat) / 1099511627776)
def q11EdgeS002G017082F00LogUp : Rat := ((288399183869 : Rat) / 274877906944)
def q11EdgeS002G017082F00LogY : Rat := ((54085107699 : Rat) / 2253108363251)
theorem q11EdgeS002G017082F00LogK_exact : logRed q11EdgeS002G017082F00LogArgument = q11EdgeS002G017082F00LogK := by
  have hBridge1 : q11EdgeS002G017082F00LogArgument = N3.frac (828907655996930025689805720029525388720121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1864161639549074077829413521816683473719 : Int) * 828907655996930025689805720029525388720121 + (15646879777945587658420189333578990092710 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082F00LogArgument.num = (828907655996930025689805720029525388720121 : Int) ∧ q11EdgeS002G017082F00LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (-1864161639549074077829413521816683473719) (15646879777945587658420189333578990092710) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 828907655996930025689805720029525388720121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (828907655996930025689805720029525388720121 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 828907655996930025689805720029525388720121 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98755654607637165478828668489528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98755654607637165478828668489528025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98755654607637165478828668489528025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (790045236861097323830629347916224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (828907655996930025689805720029525388720121 : Int) * 1 * (790045236861097323830629347916224200000000 : Int) = (828907655996930025689805720029525388720121 : Int) * 98755654607637165478828668489528025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082F00LogArgument / pow2z (3 : Int)) = N3.frac (828907655996930025689805720029525388720121) (790045236861097323830629347916224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (790045236861097323830629347916224200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790045236861097323830629347916224199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (828907655996930025689805720029525388720121 : Int) * 3 ≤ (4 : Int) * 790045236861097323830629347916224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673457979453599218253100231576320633839637 rfl
  have hBridge42 : (q11EdgeS002G017082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (790045236861097323830629347916224200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790045236861097323830629347916224199999999 rfl
  have hInt45 : (2 : Int) * 790045236861097323830629347916224200000000 ≤ (828907655996930025689805720029525388720121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 906632494268595429408158464256127766160363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G017082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G017082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 828907655996930025689805720029525388720121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G017082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G017082F00LogDown_exact : rdn (q11EdgeS002G017082F00LogArgument / pow2z q11EdgeS002G017082F00LogK) = q11EdgeS002G017082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G017082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F00LogArgument = N3.frac (828907655996930025689805720029525388720121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790045236861097323830629347916224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (828907655996930025689805720029525388720121 : Int) * 1 * (790045236861097323830629347916224200000000 : Int) = (828907655996930025689805720029525388720121 : Int) * 98755654607637165478828668489528025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F00LogArgument / pow2z q11EdgeS002G017082F00LogK) = N3.frac (828907655996930025689805720029525388720121) (790045236861097323830629347916224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790045236861097323830629347916224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1153596735475 : Int) * 790045236861097323830629347916224200000000 ≤ (828907655996930025689805720029525388720121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 638171807694846907974956024185894993680896 rfl
  have hInt18 : (828907655996930025689805720029525388720121 : Int) * 1099511627776 < ((1153596735475 : Int)+1) * 790045236861097323830629347916224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151873429166250415855673323730329206319103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082F00LogArgument / pow2z q11EdgeS002G017082F00LogK)) = N3.frac (1153596735475) 1099511627776 := root129_rdn_cert (1153596735475 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082F00LogDown = N3.frac (1153596735475) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153596735475 : Int) * 1099511627776 = (1153596735475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082F00LogArgument / pow2z q11EdgeS002G017082F00LogK)) = q11EdgeS002G017082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082F00LogUp_exact : rup (q11EdgeS002G017082F00LogArgument / pow2z q11EdgeS002G017082F00LogK) = q11EdgeS002G017082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G017082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G017082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F00LogArgument = N3.frac (828907655996930025689805720029525388720121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790045236861097323830629347916224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (828907655996930025689805720029525388720121 : Int) * 1 * (790045236861097323830629347916224200000000 : Int) = (828907655996930025689805720029525388720121 : Int) * 98755654607637165478828668489528025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F00LogArgument / pow2z q11EdgeS002G017082F00LogK) = N3.frac (828907655996930025689805720029525388720121) (790045236861097323830629347916224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790045236861097323830629347916224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1153596735476 : Int)-1) * 790045236861097323830629347916224200000000 < (828907655996930025689805720029525388720121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638171807694846907974956024185894993680895 rfl
  have hInt18 : (828907655996930025689805720029525388720121 : Int) * 1099511627776 ≤ (1153596735476 : Int) * 790045236861097323830629347916224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151873429166250415855673323730329206319104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082F00LogArgument / pow2z q11EdgeS002G017082F00LogK)) = N3.frac (1153596735476) 1099511627776 := root129_rup_cert (1153596735476 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082F00LogUp = N3.frac (288399183869) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153596735476 : Int) * 274877906944 = (288399183869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082F00LogArgument / pow2z q11EdgeS002G017082F00LogK)) = q11EdgeS002G017082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082F00LogY_exact : logCoordinate q11EdgeS002G017082F00LogDown = q11EdgeS002G017082F00LogY := by
  have hBridge1 : q11EdgeS002G017082F00LogDown = N3.frac (1153596735475) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1153596735475 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (54085107699 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082F00LogDown - (1 : Rat)) = N3.frac (54085107699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1153596735475 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2253108363251 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082F00LogDown + (1 : Rat)) = N3.frac (2253108363251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54085107699 : Int) * 1099511627776 * (2253108363251 : Int) = (54085107699 : Int) * 1099511627776 * (2253108363251 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082F00LogDown - (1 : Rat)) / (q11EdgeS002G017082F00LogDown + (1 : Rat))) = N3.frac (54085107699) (2253108363251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082F00LogDown = ((q11EdgeS002G017082F00LogDown - (1 : Rat)) / (q11EdgeS002G017082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082F00LogDown = N3.frac (54085107699) (2253108363251) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt23 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54085107699 : Int) * 2253108363251 = (54085107699 : Int) * 2253108363251 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082F00LogDown = q11EdgeS002G017082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082F00LogH0 : Rat := ((185467118010193708484658383439183075721371654087147613691125520633622935646827578767738927379307860004186173706939456894417716 : Rat) / 185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055)
def q11EdgeS002G017082F00LogH1 : Rat := ((36540081595690014974343052853832110957699239384430183491373965237363998990506855064045299428129576183 : Rat) / 109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165)
def q11EdgeS002G017082F00LogH2 : Rat := ((1439673321433067378515406315150914961162425149847850323013281838305421775776 : Rat) / 7195403734020066072594418439422291423559001060738453229809354360893567685055)
def q11EdgeS002G017082F00LogH3 : Rat := ((283606180700799657218042372959355533968641018277671 : Rat) / 1984353509745969295143655460294960133438358879506077)
def q11EdgeS002G017082F00LogH4 : Rat := ((55867797051940913701850420 : Rat) / 502573232358608416561611099)
def q11EdgeS002G017082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082F00LogP1 : Rat := ((2925198874812429074601 : Rat) / 5076497296551600167289001)
def q11EdgeS002G017082F00LogP2 : Rat := ((8556788457203901105115455399805037223309201 : Rat) / 25770824801895705131735785198635845888809855578001)
def q11EdgeS002G017082F00LogP3 : Rat := ((25030307967020832428933769642302985362878456186191126755318703801 : Rat) / 130825522436728474047171244353132571337436382922517331451079170198064867001)
def q11EdgeS002G017082F00LogP4 : Rat := ((73218628701337918094284520495367429117945262615527610670436326734565786357873251258401 : Rat) / 664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001)
def q11EdgeS002G017082F00LogP5 : Rat := ((214179050292462703062287488396610232325338673942344393038375745642995133250832353586076523970787883156973001 : Rat) / 3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001)
def q11EdgeS002G017082F00LogP6 : Rat := ((626516316923906557312826225176253590075237666998161474670965497608408403485676654097681323834109698871578981643684163622771847601 : Rat) / 17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001)
theorem q11EdgeS002G017082F00LogH6_exact : hsum (q11EdgeS002G017082F00LogY ^ 2) 6 0 = q11EdgeS002G017082F00LogH6 := by
  have hBridge1 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt2 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge6 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge8 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082F00LogH5_exact : hsum (q11EdgeS002G017082F00LogY ^ 2) 5 1 = q11EdgeS002G017082F00LogH5 := by
  have hBridge1 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt2 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge6 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge8 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2925198874812429074601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5076497296551600167289001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH6)) = q11EdgeS002G017082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 5 0 q11EdgeS002G017082F00LogH6 q11EdgeS002G017082F00LogH5 q11EdgeS002G017082F00LogH6_exact hBridge32
theorem q11EdgeS002G017082F00LogH4_exact : hsum (q11EdgeS002G017082F00LogY ^ 2) 4 2 = q11EdgeS002G017082F00LogH4 := by
  have hBridge1 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt2 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge6 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge8 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F00LogH4 = N3.frac (55867797051940913701850420) (502573232358608416561611099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55841470262067601840179011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2925198874812429074601 : Int) * (1 : Int) * (55841470262067601840179011 : Int) = (2925198874812429074601 : Int) * 5076497296551600167289001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH5) = N3.frac (2925198874812429074601) (55841470262067601840179011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55841470262067601840179011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502573232358608416561611099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55841470262067601840179011 + (2925198874812429074601 : Int) * 9) * (502573232358608416561611099 : Int) = (55867797051940913701850420 : Int) * 9 * 55841470262067601840179011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH5)) = N3.frac (55867797051940913701850420) (502573232358608416561611099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502573232358608416561611099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502573232358608416561611099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55867797051940913701850420 : Int) * 502573232358608416561611099 = (55867797051940913701850420 : Int) * 502573232358608416561611099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH5)) = q11EdgeS002G017082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 4 1 q11EdgeS002G017082F00LogH5 q11EdgeS002G017082F00LogH4 q11EdgeS002G017082F00LogH5_exact hBridge32
theorem q11EdgeS002G017082F00LogH3_exact : hsum (q11EdgeS002G017082F00LogY ^ 2) 3 3 = q11EdgeS002G017082F00LogH3 := by
  have hBridge1 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt2 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge6 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge8 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F00LogH3 = N3.frac (283606180700799657218042372959355533968641018277671) (1984353509745969295143655460294960133438358879506077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F00LogH4 = N3.frac (55867797051940913701850420) (502573232358608416561611099) := rfl
  have hInt19 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502573232358608416561611099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283479072820852756449093637184994304776908411358011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2925198874812429074601 : Int) * (55867797051940913701850420 : Int) * (283479072820852756449093637184994304776908411358011 : Int) = (18158268563842966992676539194461313104658131380 : Int) * 5076497296551600167289001 * 502573232358608416561611099 := rfl
  have hBridge23 : ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH4) = N3.frac (18158268563842966992676539194461313104658131380) (283479072820852756449093637184994304776908411358011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283479072820852756449093637184994304776908411358011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1984353509745969295143655460294960133438358879506077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283479072820852756449093637184994304776908411358011 + (18158268563842966992676539194461313104658131380 : Int) * 7) * (1984353509745969295143655460294960133438358879506077 : Int) = (283606180700799657218042372959355533968641018277671 : Int) * 7 * 283479072820852756449093637184994304776908411358011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH4)) = N3.frac (283606180700799657218042372959355533968641018277671) (1984353509745969295143655460294960133438358879506077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1984353509745969295143655460294960133438358879506077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1984353509745969295143655460294960133438358879506077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283606180700799657218042372959355533968641018277671 : Int) * 1984353509745969295143655460294960133438358879506077 = (283606180700799657218042372959355533968641018277671 : Int) * 1984353509745969295143655460294960133438358879506077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH4)) = q11EdgeS002G017082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 3 2 q11EdgeS002G017082F00LogH4 q11EdgeS002G017082F00LogH3 q11EdgeS002G017082F00LogH4_exact hBridge32
theorem q11EdgeS002G017082F00LogH2_exact : hsum (q11EdgeS002G017082F00LogY ^ 2) 2 4 = q11EdgeS002G017082F00LogH2 := by
  have hBridge1 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt2 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge6 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge8 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F00LogH2 = N3.frac (1439673321433067378515406315150914961162425149847850323013281838305421775776) (7195403734020066072594418439422291423559001060738453229809354360893567685055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F00LogH3 = N3.frac (283606180700799657218042372959355533968641018277671) (1984353509745969295143655460294960133438358879506077) := rfl
  have hInt19 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1984353509745969295143655460294960133438358879506077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1439080746804013214518883687884458284711800212147690645961870872178713537011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2925198874812429074601 : Int) * (283606180700799657218042372959355533968641018277671 : Int) * (1439080746804013214518883687884458284711800212147690645961870872178713537011 : Int) = (118514925810832799304525453291335290124987540031935410282193225341647753 : Int) * 5076497296551600167289001 * 1984353509745969295143655460294960133438358879506077 := rfl
  have hBridge23 : ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH3) = N3.frac (118514925810832799304525453291335290124987540031935410282193225341647753) (1439080746804013214518883687884458284711800212147690645961870872178713537011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1439080746804013214518883687884458284711800212147690645961870872178713537011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7195403734020066072594418439422291423559001060738453229809354360893567685055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1439080746804013214518883687884458284711800212147690645961870872178713537011 + (118514925810832799304525453291335290124987540031935410282193225341647753 : Int) * 5) * (7195403734020066072594418439422291423559001060738453229809354360893567685055 : Int) = (1439673321433067378515406315150914961162425149847850323013281838305421775776 : Int) * 5 * 1439080746804013214518883687884458284711800212147690645961870872178713537011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH3)) = N3.frac (1439673321433067378515406315150914961162425149847850323013281838305421775776) (7195403734020066072594418439422291423559001060738453229809354360893567685055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7195403734020066072594418439422291423559001060738453229809354360893567685055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7195403734020066072594418439422291423559001060738453229809354360893567685055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1439673321433067378515406315150914961162425149847850323013281838305421775776 : Int) * 7195403734020066072594418439422291423559001060738453229809354360893567685055 = (1439673321433067378515406315150914961162425149847850323013281838305421775776 : Int) * 7195403734020066072594418439422291423559001060738453229809354360893567685055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH3)) = q11EdgeS002G017082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 2 3 q11EdgeS002G017082F00LogH3 q11EdgeS002G017082F00LogH2 q11EdgeS002G017082F00LogH3_exact hBridge32
theorem q11EdgeS002G017082F00LogH1_exact : hsum (q11EdgeS002G017082F00LogY ^ 2) 1 5 = q11EdgeS002G017082F00LogH1 := by
  have hBridge1 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt2 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge6 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge8 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F00LogH1 = N3.frac (36540081595690014974343052853832110957699239384430183491373965237363998990506855064045299428129576183) (109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F00LogH2 = N3.frac (1439673321433067378515406315150914961162425149847850323013281838305421775776) (7195403734020066072594418439422291423559001060738453229809354360893567685055) := rfl
  have hInt19 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7195403734020066072594418439422291423559001060738453229809354360893567685055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36527447603350154530664275813949450663320334437469183947506136819021007462473890535234743358733580055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2925198874812429074601 : Int) * (1439673321433067378515406315150914961162425149847850323013281838305421775776 : Int) * (36527447603350154530664275813949450663320334437469183947506136819021007462473890535234743358733580055 : Int) = (4211330779953481226259013294220098126301648986999847955942806114330509344321509603518689798665376 : Int) * 5076497296551600167289001 * 7195403734020066072594418439422291423559001060738453229809354360893567685055 := rfl
  have hBridge23 : ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH2) = N3.frac (4211330779953481226259013294220098126301648986999847955942806114330509344321509603518689798665376) (36527447603350154530664275813949450663320334437469183947506136819021007462473890535234743358733580055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36527447603350154530664275813949450663320334437469183947506136819021007462473890535234743358733580055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36527447603350154530664275813949450663320334437469183947506136819021007462473890535234743358733580055 + (4211330779953481226259013294220098126301648986999847955942806114330509344321509603518689798665376 : Int) * 3) * (109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165 : Int) = (36540081595690014974343052853832110957699239384430183491373965237363998990506855064045299428129576183 : Int) * 3 * 36527447603350154530664275813949450663320334437469183947506136819021007462473890535234743358733580055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH2)) = N3.frac (36540081595690014974343052853832110957699239384430183491373965237363998990506855064045299428129576183) (109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36540081595690014974343052853832110957699239384430183491373965237363998990506855064045299428129576183 : Int) * 109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165 = (36540081595690014974343052853832110957699239384430183491373965237363998990506855064045299428129576183 : Int) * 109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH2)) = q11EdgeS002G017082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 1 4 q11EdgeS002G017082F00LogH2 q11EdgeS002G017082F00LogH1 q11EdgeS002G017082F00LogH2_exact hBridge32
theorem q11EdgeS002G017082F00LogH0_exact : hsum (q11EdgeS002G017082F00LogY ^ 2) 0 6 = q11EdgeS002G017082F00LogH0 := by
  have hBridge1 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt2 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge6 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge8 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F00LogH0 = N3.frac (185467118010193708484658383439183075721371654087147613691125520633622935646827578767738927379307860004186173706939456894417716) (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F00LogH1 = N3.frac (36540081595690014974343052853832110957699239384430183491373965237363998990506855064045299428129576183) (109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165) := rfl
  have hInt19 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2925198874812429074601 : Int) * (36540081595690014974343052853832110957699239384430183491373965237363998990506855064045299428129576183 : Int) * (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 : Int) = (35629001856422259910874302464471178915485643566657856929918232895613963472994455377025563405262211126182694676224339942661 : Int) * 5076497296551600167289001 * 109582342810050463591992827441848351989961003312407551842518410457063022387421671605704230076200740165 := rfl
  have hBridge23 : ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH1) = N3.frac (35629001856422259910874302464471178915485643566657856929918232895613963472994455377025563405262211126182694676224339942661) (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 + (35629001856422259910874302464471178915485643566657856929918232895613963472994455377025563405262211126182694676224339942661 : Int) * 1) * (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 : Int) = (185467118010193708484658383439183075721371654087147613691125520633622935646827578767738927379307860004186173706939456894417716 : Int) * 1 * 185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH1)) = N3.frac (185467118010193708484658383439183075721371654087147613691125520633622935646827578767738927379307860004186173706939456894417716) (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185467118010193708484658383439183075721371654087147613691125520633622935646827578767738927379307860004186173706939456894417716 : Int) * 185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 = (185467118010193708484658383439183075721371654087147613691125520633622935646827578767738927379307860004186173706939456894417716 : Int) * 185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082F00LogY ^ 2) * q11EdgeS002G017082F00LogH1)) = q11EdgeS002G017082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 0 5 q11EdgeS002G017082F00LogH1 q11EdgeS002G017082F00LogH0 q11EdgeS002G017082F00LogH1_exact hBridge32
theorem q11EdgeS002G017082F00LogP0_exact : (q11EdgeS002G017082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082F00LogP0 := by
  have hBridge1 : q11EdgeS002G017082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082F00LogP1_exact : (q11EdgeS002G017082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082F00LogP1 := by
  have hBridge1 : q11EdgeS002G017082F00LogP1 = N3.frac (2925198874812429074601) (5076497296551600167289001) := rfl
  have hBridge2 : q11EdgeS002G017082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt4 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge8 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge10 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2925198874812429074601 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 1 * 5076497296551600167289001 := rfl
  have hBridge15 : (q11EdgeS002G017082F00LogP0 * (q11EdgeS002G017082F00LogY ^ 2)) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2925198874812429074601 : Int) * 5076497296551600167289001 = (2925198874812429074601 : Int) * 5076497296551600167289001 := rfl
  have hBridge19 : (q11EdgeS002G017082F00LogP0 * (q11EdgeS002G017082F00LogY ^ 2)) = q11EdgeS002G017082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 0 q11EdgeS002G017082F00LogP0 q11EdgeS002G017082F00LogP1 q11EdgeS002G017082F00LogP0_exact hBridge19
theorem q11EdgeS002G017082F00LogP2_exact : (q11EdgeS002G017082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082F00LogP2 := by
  have hBridge1 : q11EdgeS002G017082F00LogP2 = N3.frac (8556788457203901105115455399805037223309201) (25770824801895705131735785198635845888809855578001) := rfl
  have hBridge2 : q11EdgeS002G017082F00LogP1 = N3.frac (2925198874812429074601) (5076497296551600167289001) := rfl
  have hBridge3 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt4 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge8 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge10 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge9.trans hBridge8
  have hInt11 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25770824801895705131735785198635845888809855578001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2925198874812429074601 : Int) * (2925198874812429074601 : Int) * (25770824801895705131735785198635845888809855578001 : Int) = (8556788457203901105115455399805037223309201 : Int) * 5076497296551600167289001 * 5076497296551600167289001 := rfl
  have hBridge15 : (q11EdgeS002G017082F00LogP1 * (q11EdgeS002G017082F00LogY ^ 2)) = N3.frac (8556788457203901105115455399805037223309201) (25770824801895705131735785198635845888809855578001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25770824801895705131735785198635845888809855578001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25770824801895705131735785198635845888809855578001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8556788457203901105115455399805037223309201 : Int) * 25770824801895705131735785198635845888809855578001 = (8556788457203901105115455399805037223309201 : Int) * 25770824801895705131735785198635845888809855578001 := rfl
  have hBridge19 : (q11EdgeS002G017082F00LogP1 * (q11EdgeS002G017082F00LogY ^ 2)) = q11EdgeS002G017082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 1 q11EdgeS002G017082F00LogP1 q11EdgeS002G017082F00LogP2 q11EdgeS002G017082F00LogP1_exact hBridge19
theorem q11EdgeS002G017082F00LogP3_exact : (q11EdgeS002G017082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082F00LogP3 := by
  have hBridge1 : q11EdgeS002G017082F00LogP3 = N3.frac (25030307967020832428933769642302985362878456186191126755318703801) (130825522436728474047171244353132571337436382922517331451079170198064867001) := rfl
  have hBridge2 : q11EdgeS002G017082F00LogP2 = N3.frac (8556788457203901105115455399805037223309201) (25770824801895705131735785198635845888809855578001) := rfl
  have hBridge3 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt4 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge8 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge10 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge9.trans hBridge8
  have hInt11 : (25770824801895705131735785198635845888809855578001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130825522436728474047171244353132571337436382922517331451079170198064867001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8556788457203901105115455399805037223309201 : Int) * (2925198874812429074601 : Int) * (130825522436728474047171244353132571337436382922517331451079170198064867001 : Int) = (25030307967020832428933769642302985362878456186191126755318703801 : Int) * 25770824801895705131735785198635845888809855578001 * 5076497296551600167289001 := rfl
  have hBridge15 : (q11EdgeS002G017082F00LogP2 * (q11EdgeS002G017082F00LogY ^ 2)) = N3.frac (25030307967020832428933769642302985362878456186191126755318703801) (130825522436728474047171244353132571337436382922517331451079170198064867001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130825522436728474047171244353132571337436382922517331451079170198064867001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130825522436728474047171244353132571337436382922517331451079170198064867001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25030307967020832428933769642302985362878456186191126755318703801 : Int) * 130825522436728474047171244353132571337436382922517331451079170198064867001 = (25030307967020832428933769642302985362878456186191126755318703801 : Int) * 130825522436728474047171244353132571337436382922517331451079170198064867001 := rfl
  have hBridge19 : (q11EdgeS002G017082F00LogP2 * (q11EdgeS002G017082F00LogY ^ 2)) = q11EdgeS002G017082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 2 q11EdgeS002G017082F00LogP2 q11EdgeS002G017082F00LogP3 q11EdgeS002G017082F00LogP2_exact hBridge19
theorem q11EdgeS002G017082F00LogP4_exact : (q11EdgeS002G017082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082F00LogP4 := by
  have hBridge1 : q11EdgeS002G017082F00LogP4 = N3.frac (73218628701337918094284520495367429117945262615527610670436326734565786357873251258401) (664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001) := rfl
  have hBridge2 : q11EdgeS002G017082F00LogP3 = N3.frac (25030307967020832428933769642302985362878456186191126755318703801) (130825522436728474047171244353132571337436382922517331451079170198064867001) := rfl
  have hBridge3 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt4 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge8 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge10 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge9.trans hBridge8
  have hInt11 : (130825522436728474047171244353132571337436382922517331451079170198064867001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25030307967020832428933769642302985362878456186191126755318703801 : Int) * (2925198874812429074601 : Int) * (664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001 : Int) = (73218628701337918094284520495367429117945262615527610670436326734565786357873251258401 : Int) * 130825522436728474047171244353132571337436382922517331451079170198064867001 * 5076497296551600167289001 := rfl
  have hBridge15 : (q11EdgeS002G017082F00LogP3 * (q11EdgeS002G017082F00LogY ^ 2)) = N3.frac (73218628701337918094284520495367429117945262615527610670436326734565786357873251258401) (664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73218628701337918094284520495367429117945262615527610670436326734565786357873251258401 : Int) * 664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001 = (73218628701337918094284520495367429117945262615527610670436326734565786357873251258401 : Int) * 664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001 := rfl
  have hBridge19 : (q11EdgeS002G017082F00LogP3 * (q11EdgeS002G017082F00LogY ^ 2)) = q11EdgeS002G017082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 3 q11EdgeS002G017082F00LogP3 q11EdgeS002G017082F00LogP4 q11EdgeS002G017082F00LogP3_exact hBridge19
theorem q11EdgeS002G017082F00LogP5_exact : (q11EdgeS002G017082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082F00LogP5 := by
  have hBridge1 : q11EdgeS002G017082F00LogP5 = N3.frac (214179050292462703062287488396610232325338673942344393038375745642995133250832353586076523970787883156973001) (3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001) := rfl
  have hBridge2 : q11EdgeS002G017082F00LogP4 = N3.frac (73218628701337918094284520495367429117945262615527610670436326734565786357873251258401) (664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001) := rfl
  have hBridge3 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt4 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge8 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge10 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge9.trans hBridge8
  have hInt11 : (664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73218628701337918094284520495367429117945262615527610670436326734565786357873251258401 : Int) * (2925198874812429074601 : Int) * (3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001 : Int) = (214179050292462703062287488396610232325338673942344393038375745642995133250832353586076523970787883156973001 : Int) * 664135410970002809648441378435444557514915171590348799045566123982200135681343464276995333795156001 * 5076497296551600167289001 := rfl
  have hBridge15 : (q11EdgeS002G017082F00LogP4 * (q11EdgeS002G017082F00LogY ^ 2)) = N3.frac (214179050292462703062287488396610232325338673942344393038375745642995133250832353586076523970787883156973001) (3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214179050292462703062287488396610232325338673942344393038375745642995133250832353586076523970787883156973001 : Int) * 3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001 = (214179050292462703062287488396610232325338673942344393038375745642995133250832353586076523970787883156973001 : Int) * 3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001 := rfl
  have hBridge19 : (q11EdgeS002G017082F00LogP4 * (q11EdgeS002G017082F00LogY ^ 2)) = q11EdgeS002G017082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 4 q11EdgeS002G017082F00LogP4 q11EdgeS002G017082F00LogP5 q11EdgeS002G017082F00LogP4_exact hBridge19
theorem q11EdgeS002G017082F00LogP6_exact : (q11EdgeS002G017082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082F00LogP6 := by
  have hBridge1 : q11EdgeS002G017082F00LogP6 = N3.frac (626516316923906557312826225176253590075237666998161474670965497608408403485676654097681323834109698871578981643684163622771847601) (17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001) := rfl
  have hBridge2 : q11EdgeS002G017082F00LogP5 = N3.frac (214179050292462703062287488396610232325338673942344393038375745642995133250832353586076523970787883156973001) (3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001) := rfl
  have hBridge3 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hInt4 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge8 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge10 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge9.trans hBridge8
  have hInt11 : (3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214179050292462703062287488396610232325338673942344393038375745642995133250832353586076523970787883156973001 : Int) * (2925198874812429074601 : Int) * (17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001 : Int) = (626516316923906557312826225176253590075237666998161474670965497608408403485676654097681323834109698871578981643684163622771847601 : Int) * 3371481618333405204086318347940338264408293971701471924258101861831405848788265169315670942107319959873818018404786046445001 * 5076497296551600167289001 := rfl
  have hBridge15 : (q11EdgeS002G017082F00LogP5 * (q11EdgeS002G017082F00LogY ^ 2)) = N3.frac (626516316923906557312826225176253590075237666998161474670965497608408403485676654097681323834109698871578981643684163622771847601) (17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (626516316923906557312826225176253590075237666998161474670965497608408403485676654097681323834109698871578981643684163622771847601 : Int) * 17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001 = (626516316923906557312826225176253590075237666998161474670965497608408403485676654097681323834109698871578981643684163622771847601 : Int) * 17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001 := rfl
  have hBridge19 : (q11EdgeS002G017082F00LogP5 * (q11EdgeS002G017082F00LogY ^ 2)) = q11EdgeS002G017082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00LogY ^ 2) 5 q11EdgeS002G017082F00LogP5 q11EdgeS002G017082F00LogP6 q11EdgeS002G017082F00LogP5_exact hBridge19
def q11EdgeS002G017082F00LogPositive : QI := ⟨((2339167109769 : Rat) / 1099511627776), ((1169583554885 : Rat) / 549755813888)⟩
theorem q11EdgeS002G017082F00LogPositive_exact : logPos q11EdgeS002G017082F00LogArgument q11EdgeS002G017082F00LogK = q11EdgeS002G017082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082F00LogArgument q11EdgeS002G017082F00LogK q11EdgeS002G017082F00LogDown q11EdgeS002G017082F00LogUp q11EdgeS002G017082F00LogY q11EdgeS002G017082F00LogH0 q11EdgeS002G017082F00LogP6 q11EdgeS002G017082F00LogPositive
    q11EdgeS002G017082F00LogDown_exact q11EdgeS002G017082F00LogUp_exact q11EdgeS002G017082F00LogY_exact q11EdgeS002G017082F00LogH0_exact q11EdgeS002G017082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F00LogDown = N3.frac (1153596735475) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082F00LogUp = N3.frac (288399183869) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G017082F00LogY = N3.frac (54085107699) (2253108363251) := rfl
  have hBridge7 : q11EdgeS002G017082F00LogH0 = N3.frac (185467118010193708484658383439183075721371654087147613691125520633622935646827578767738927379307860004186173706939456894417716) (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055) := rfl
  have hBridge8 : q11EdgeS002G017082F00LogP6 = N3.frac (626516316923906557312826225176253590075237666998161474670965497608408403485676654097681323834109698871578981643684163622771847601) (17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1153596735475 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153596735474 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2253108363251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2253108363250 rfl
  have hInt15 : (0 : Int) * 2253108363251 ≤ (54085107699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54085107699 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G017082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54085107699 : Int) * (185467118010193708484658383439183075721371654087147613691125520633622935646827578767738927379307860004186173706939456894417716 : Int) * (417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805 : Int) = (10031009052204469303244958757531454666968458027309152218195370703996943195015215825336565594024605432403623795786542589807150241753595484 : Int) * 2253108363251 * 185431489008337286224747509136718604542456168443580955834195602400727321683354584312361901815902597793059991012263232554475055 := rfl
  have hBridge21 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0) = N3.frac (10031009052204469303244958757531454666968458027309152218195370703996943195015215825336565594024605432403623795786542589807150241753595484) (417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10031009052204469303244958757531454666968458027309152218195370703996943195015215825336565594024605432403623795786542589807150241753595484 : Int) * (417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805 : Int) = (20062018104408938606489917515062909333936916054618304436390741407993886390030431650673131188049210864807247591573085179614300483507190968 : Int) * 1 * 417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0)) = N3.frac (20062018104408938606489917515062909333936916054618304436390741407993886390030431650673131188049210864807247591573085179614300483507190968) (417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38562664595285939069557077358230974446609146076278569344905786177510673271033452711323405675121985202524072499499213836827793885520048369730993564984804052597251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54085107699 : Int) * (626516316923906557312826225176253590075237666998161474670965497608408403485676654097681323834109698871578981643684163622771847601 : Int) * (38562664595285939069557077358230974446609146076278569344905786177510673271033452711323405675121985202524072499499213836827793885520048369730993564984804052597251 : Int) = (33885202476010302540076522422729300676554626732617061392571829526463895430499468840763064065748718673249807992383402032678353386405299780099 : Int) * 2253108363251 * 17115317320842945369701021375346969089119242168872833552444057461361974824923943096769507644774047107687108911356763491839760327172629880123818734001 := rfl
  have hBridge31 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) = N3.frac (33885202476010302540076522422729300676554626732617061392571829526463895430499468840763064065748718673249807992383402032678353386405299780099) (38562664595285939069557077358230974446609146076278569344905786177510673271033452711323405675121985202524072499499213836827793885520048369730993564984804052597251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2253108363251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (54085107699 : Int) * (54085107699 : Int) * (5076497296551600167289001 : Int) = (2925198874812429074601 : Int) * 2253108363251 * 2253108363251 := rfl
  have hBridge36 : (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) = N3.frac (2925198874812429074601) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G017082F00LogY ^ 2) = (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogY) := pow_two q11EdgeS002G017082F00LogY
  have hBridge38 : (q11EdgeS002G017082F00LogY ^ 2) = N3.frac (2925198874812429074601) (5076497296551600167289001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5076497296551600167289001 - (2925198874812429074601 : Int) * 1) * (5076497296551600167289001 : Int) = (5073572097676787738214400 : Int) * 1 * 5076497296551600167289001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2)) = N3.frac (5073572097676787738214400) (5076497296551600167289001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38562664595285939069557077358230974446609146076278569344905786177510673271033452711323405675121985202524072499499213836827793885520048369730993564984804052597251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5076497296551600167289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38540443867785399380984569769376899930373173378128651607844610839286662086900622329216713974483366494857425679533134985140783898940422177204605402133073127014400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5073572097676787738214400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (33885202476010302540076522422729300676554626732617061392571829526463895430499468840763064065748718673249807992383402032678353386405299780099 : Int) * 5076497296551600167289001 * (38540443867785399380984569769376899930373173378128651607844610839286662086900622329216713974483366494857425679533134985140783898940422177204605402133073127014400 : Int) = (33885202476010302540076522422729300676554626732617061392571829526463895430499468840763064065748718673249807992383402032678353386405299780099 : Int) * 38562664595285939069557077358230974446609146076278569344905786177510673271033452711323405675121985202524072499499213836827793885520048369730993564984804052597251 * (5073572097676787738214400 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2))) = N3.frac (33885202476010302540076522422729300676554626732617061392571829526463895430499468840763064065748718673249807992383402032678353386405299780099) (38540443867785399380984569769376899930373173378128651607844610839286662086900622329216713974483366494857425679533134985140783898940422177204605402133073127014400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38540443867785399380984569769376899930373173378128651607844610839286662086900622329216713974483366494857425679533134985140783898940422177204605402133073127014400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19270221933892699690492284884688449965186586689064325803922305419643331043450311164608356987241683247428712839766567492570391949470211088602302701066536563507200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (33885202476010302540076522422729300676554626732617061392571829526463895430499468840763064065748718673249807992383402032678353386405299780099 : Int) * (19270221933892699690492284884688449965186586689064325803922305419643331043450311164608356987241683247428712839766567492570391949470211088602302701066536563507200 : Int) = (33885202476010302540076522422729300676554626732617061392571829526463895430499468840763064065748718673249807992383402032678353386405299780099 : Int) * 1 * 38540443867785399380984569769376899930373173378128651607844610839286662086900622329216713974483366494857425679533134985140783898940422177204605402133073127014400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2)))) = N3.frac (33885202476010302540076522422729300676554626732617061392571829526463895430499468840763064065748718673249807992383402032678353386405299780099) (19270221933892699690492284884688449965186586689064325803922305419643331043450311164608356987241683247428712839766567492570391949470211088602302701066536563507200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G017082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G017082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G017082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G017082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((288399183869 : Int) * 1099511627776 - (1153596735475 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G017082F00LogUp - q11EdgeS002G017082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1153596735475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1153596735475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1153596735475 : Int) = (1 : Int) * 1099511627776 * (1153596735475 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G017082F00LogUp - q11EdgeS002G017082F00LogDown) / q11EdgeS002G017082F00LogDown) = N3.frac (1) (1153596735475) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19270221933892699690492284884688449965186586689064325803922305419643331043450311164608356987241683247428712839766567492570391949470211088602302701066536563507200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20062018104408938606489917515062909333936916054618304436390741407993886390030431650673131188049210864807247591573085179614300483507190968 : Int) * 19270221933892699690492284884688449965186586689064325803922305419643331043450311164608356987241683247428712839766567492570391949470211088602302701066536563507200 - (33885202476010302540076522422729300676554626732617061392571829526463895430499468840763064065748718673249807992383402032678353386405299780099 : Int) * 417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805) * (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 : Int) = (10178609527761575144444520641194608054895222063748627411199944957116281721468484820142139199599719371411275099733896996235923934015927416969504512912610915172831 : Int) * 417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805 * 19270221933892699690492284884688449965186586689064325803922305419643331043450311164608356987241683247428712839766567492570391949470211088602302701066536563507200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2))))) = N3.frac (10178609527761575144444520641194608054895222063748627411199944957116281721468484820142139199599719371411275099733896996235923934015927416969504512912610915172831) (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G017082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10178609527761575144444520641194608054895222063748627411199944957116281721468484820142139199599719371411275099733896996235923934015927416969504512912610915172831 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200) * (4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000 : Int) = (8601434890780491787420367855716666690666033433582260926156891382662181796810286339144800274146208526263743164199083560556009630133505432503305929190272134673306248370518458659 : Int) * 211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2))))) + ((q11EdgeS002G017082F00LogK : Rat) * L2.lo)) = N3.frac (8601434890780491787420367855716666690666033433582260926156891382662181796810286339144800274146208526263743164199083560556009630133505432503305929190272134673306248370518458659) (4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19270221933892699690492284884688449965186586689064325803922305419643331043450311164608356987241683247428712839766567492570391949470211088602302701066536563507200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20062018104408938606489917515062909333936916054618304436390741407993886390030431650673131188049210864807247591573085179614300483507190968 : Int) * 19270221933892699690492284884688449965186586689064325803922305419643331043450311164608356987241683247428712839766567492570391949470211088602302701066536563507200 + (33885202476010302540076522422729300676554626732617061392571829526463895430499468840763064065748718673249807992383402032678353386405299780099 : Int) * 417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805) * (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 : Int) = (10178609527761575145189995095666834710776905557048672026084146745233857072105065069724344899070707685908062509180368807047419709848362261688428287413527510335009 : Int) * 417797238694770620058795969241771223065614151421325443536898573061284701969940009551093205926397866836760361156493182569979670866558203805 * 19270221933892699690492284884688449965186586689064325803922305419643331043450311164608356987241683247428712839766567492570391949470211088602302701066536563507200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2))))) = N3.frac (10178609527761575145189995095666834710776905557048672026084146745233857072105065069724344899070707685908062509180368807047419709848362261688428287413527510335009) (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1153596735475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10178609527761575145189995095666834710776905557048672026084146745233857072105065069724344899070707685908062509180368807047419709848362261688428287413527510335009 : Int) * 1153596735475 + (1 : Int) * 211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200) * (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 : Int) = (10178609527945324313989037198898749747963980559435179151077107738202937283619154992151839208559744277063433744625928996155263494264108301266715541472840433090081 : Int) * 211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 * 1153596735475 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2))))) + ((q11EdgeS002G017082F00LogUp - q11EdgeS002G017082F00LogDown) / q11EdgeS002G017082F00LogDown)) = N3.frac (10178609527945324313989037198898749747963980559435179151077107738202937283619154992151839208559744277063433744625928996155263494264108301266715541472840433090081) (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G017082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10178609527945324313989037198898749747963980559435179151077107738202937283619154992151839208559744277063433744625928996155263494264108301266715541472840433090081 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200) * (4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000 : Int) = (8601434890783996524705608675295268542756010772313669438057379666617293840451950963375336352282535987012114945080412287268894286733703751205088803543542598308581631158894231261 : Int) * 211972441272819696595415133731572949617052453579707583843145359616076641477953422810691926859658515721715841237432242418274311444172321974625329711731902198579200 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2))))) + ((q11EdgeS002G017082F00LogUp - q11EdgeS002G017082F00LogDown) / q11EdgeS002G017082F00LogDown)) + ((q11EdgeS002G017082F00LogK : Rat) * L2.hi)) = N3.frac (8601434890783996524705608675295268542756010772313669438057379666617293840451950963375336352282535987012114945080412287268894286733703751205088803543542598308581631158894231261) (4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2339167109769 : Int) * 4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000 ≤ (8601434890780491787420367855716666690666033433582260926156891382662181796810286339144800274146208526263743164199083560556009630133505432503305929190272134673306248370518458659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57537174526553423764328537552507450353292902676198233745975461394243591598984513294704843259874753340370027779897610730658409002128295285656799281962225620498049211652112384 rfl
  have hInt114 : (8601434890780491787420367855716666690666033433582260926156891382662181796810286339144800274146208526263743164199083560556009630133505432503305929190272134673306248370518458659 : Int) * 1099511627776 < ((2339167109769 : Int)+1) * 4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3985516286029852532416532625235367717818636525037340581621634699740030728582927390290575133769134411884007437228499347015357357984190712103894930144076558379501950788347887615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2))))) + ((q11EdgeS002G017082F00LogK : Rat) * L2.lo))) = N3.frac (2339167109769) 1099511627776 := root129_rdn_cert (2339167109769 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2339167109770 : Int)-1) * 4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000 < (8601434890783996524705608675295268542756010772313669438057379666617293840451950963375336352282535987012114945080412287268894286733703751205088803543542598308581631158894231261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3911036571948926178793181307211878773876796679603938654448121882302865433591079270063235649270878691794114221613160181749493849217839588770147540085812729289037513998295105535 rfl
  have hInt118 : (8601434890783996524705608675295268542756010772313669438057379666617293840451950963375336352282535987012114945080412287268894286733703751205088803543542598308581631158894231261 : Int) * 1099511627776 ≤ (2339167109770 : Int) * 4043053460556405956180861162787875168171929427713538815367610161134274320181911903585279977029009165224377465008396957746015766986319007389551729426038784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132016888607479777387679855575996394295132748109600160919488278831408886590832633522044327758130473430263243395236775996521917768479418619404189340226054710962486001704894464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2))))) + ((q11EdgeS002G017082F00LogUp - q11EdgeS002G017082F00LogDown) / q11EdgeS002G017082F00LogDown)) + ((q11EdgeS002G017082F00LogK : Rat) * L2.hi))) = N3.frac (2339167109770) 1099511627776 := root129_rup_cert (2339167109770 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G017082F00LogPositive.lo = N3.frac (2339167109769) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G017082F00LogPositive.hi = N3.frac (1169583554885) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2339167109769 : Int) * 1099511627776 = (2339167109769 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2))))) + ((q11EdgeS002G017082F00LogK : Rat) * L2.lo))) = q11EdgeS002G017082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2339167109770 : Int) * 549755813888 = (1169583554885 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082F00LogY * q11EdgeS002G017082F00LogP6) / ((1 : Rat) - (q11EdgeS002G017082F00LogY ^ 2))))) + ((q11EdgeS002G017082F00LogUp - q11EdgeS002G017082F00LogDown) / q11EdgeS002G017082F00LogDown)) + ((q11EdgeS002G017082F00LogK : Rat) * L2.hi))) = q11EdgeS002G017082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G017082F00LogValue : QI := ⟨((2339167109769 : Rat) / 1099511627776), ((1169583554885 : Rat) / 549755813888)⟩
theorem q11EdgeS002G017082F00LogValue_exact : logI q11EdgeS002G017082F00LogArgument = q11EdgeS002G017082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082F00LogArgument q11EdgeS002G017082F00LogK q11EdgeS002G017082F00LogPositive q11EdgeS002G017082F00LogValue q11EdgeS002G017082F00LogK_exact q11EdgeS002G017082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F00LogArgument = N3.frac (828907655996930025689805720029525388720121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (828907655996930025689805720029525388720121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 828907655996930025689805720029525388720120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082F00LogPositive.lo = N3.frac (2339167109769) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G017082F00LogPositive.hi = N3.frac (1169583554885) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G017082F00LogValue.lo = N3.frac (2339167109769) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G017082F00LogValue.hi = N3.frac (1169583554885) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2339167109769 : Int) * 1099511627776 = (2339167109769 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G017082F00LogPositive.lo = q11EdgeS002G017082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1169583554885 : Int) * 549755813888 = (1169583554885 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G017082F00LogPositive.hi = q11EdgeS002G017082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082F00AtanMagnitude : Rat := ((908863592662373239989 : Rat) / 53615538137500000000)
def q11EdgeS002G017082F00AtanReduced : Rat := ((53615538137500000000 : Rat) / 908863592662373239989)
def q11EdgeS002G017082F00AtanRatio : Rat := ((53615538137500000000 : Rat) / 908863592662373239989)
def q11EdgeS002G017082F00AtanDown : Rat := ((64862217045 : Rat) / 1099511627776)
def q11EdgeS002G017082F00AtanUp : Rat := ((32431108523 : Rat) / 549755813888)
def q11EdgeS002G017082F00AtanIndex : Nat := 0
theorem q11EdgeS002G017082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082F00AtanArgument = q11EdgeS002G017082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082F00AtanArgument = N3.frac (908863592662373239989) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (908863592662373239989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908863592662373239989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082F00AtanMagnitude = N3.frac (908863592662373239989) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908863592662373239989 : Int) * 53615538137500000000 = (908863592662373239989 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082F00AtanArgument = q11EdgeS002G017082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082F00AtanMagnitude = q11EdgeS002G017082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G017082F00AtanMagnitude = N3.frac (908863592662373239989) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (908863592662373239989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 855248054524873239988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (908863592662373239989 : Int) = (53615538137500000000 : Int) * 1 * (908863592662373239989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082F00AtanMagnitude) = N3.frac (53615538137500000000) (908863592662373239989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082F00AtanReduced = N3.frac (53615538137500000000) (908863592662373239989) := rfl
  have hInt14 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 908863592662373239989 = (53615538137500000000 : Int) * 908863592662373239989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082F00AtanMagnitude) = q11EdgeS002G017082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082F00AtanIndex_exact : atIdx q11EdgeS002G017082F00AtanReduced = q11EdgeS002G017082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G017082F00AtanReduced = N3.frac (53615538137500000000) (908863592662373239989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (908863592662373239989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908863592662373239988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53615538137500000000 : Int) * 8 < (1 : Int) * 908863592662373239989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479939287562373239988 rfl
  have hBridge13 : q11EdgeS002G017082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082F00AtanIndex]
theorem q11EdgeS002G017082F00AtanRatio_exact : (q11EdgeS002G017082F00AtanReduced - (q11EdgeS002G017082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082F00AtanReduced * ((q11EdgeS002G017082F00AtanIndex : Rat) / 4)) = q11EdgeS002G017082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G017082F00AtanReduced = N3.frac (53615538137500000000) (908863592662373239989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 1 - (0 : Int) * 908863592662373239989) * (908863592662373239989 : Int) = (53615538137500000000 : Int) * 908863592662373239989 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082F00AtanReduced - ((q11EdgeS002G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (53615538137500000000) (908863592662373239989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908863592662373239989 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082F00AtanReduced * ((q11EdgeS002G017082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082F00AtanReduced * ((q11EdgeS002G017082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53615538137500000000 : Int) * 1 * (908863592662373239989 : Int) = (53615538137500000000 : Int) * 908863592662373239989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082F00AtanReduced - ((q11EdgeS002G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082F00AtanReduced * ((q11EdgeS002G017082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53615538137500000000) (908863592662373239989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082F00AtanRatio = N3.frac (53615538137500000000) (908863592662373239989) := rfl
  have hInt35 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908863592662373239989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53615538137500000000 : Int) * 908863592662373239989 = (53615538137500000000 : Int) * 908863592662373239989 := rfl
  have hBridge38 : ((q11EdgeS002G017082F00AtanReduced - ((q11EdgeS002G017082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082F00AtanReduced * ((q11EdgeS002G017082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082F00AtanDown_exact : rdn q11EdgeS002G017082F00AtanRatio = q11EdgeS002G017082F00AtanDown := by
  have hBridge1 : q11EdgeS002G017082F00AtanRatio = N3.frac (53615538137500000000) (908863592662373239989) := rfl
  have hInt2 : 0 < (908863592662373239989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64862217045 : Int) * 908863592662373239989 ≤ (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83509810233608587495 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 < ((64862217045 : Int)+1) * 908863592662373239989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825353782428764652493 rfl
  have hBridge5 : (rdn q11EdgeS002G017082F00AtanRatio) = N3.frac (64862217045) 1099511627776 := root129_rdn_cert (64862217045 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64862217045 : Int) * 1099511627776 = (64862217045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082F00AtanRatio) = q11EdgeS002G017082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082F00AtanUp_exact : rup q11EdgeS002G017082F00AtanRatio = q11EdgeS002G017082F00AtanUp := by
  have hBridge1 : q11EdgeS002G017082F00AtanRatio = N3.frac (53615538137500000000) (908863592662373239989) := rfl
  have hInt2 : 0 < (908863592662373239989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64862217046 : Int)-1) * 908863592662373239989 < (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83509810233608587494 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 ≤ (64862217046 : Int) * 908863592662373239989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 825353782428764652494 rfl
  have hBridge5 : (rup q11EdgeS002G017082F00AtanRatio) = N3.frac (64862217046) 1099511627776 := root129_rup_cert (64862217046 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082F00AtanUp = N3.frac (32431108523) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64862217046 : Int) * 549755813888 = (32431108523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082F00AtanRatio) = q11EdgeS002G017082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082F00AtanH0 : Rat := ((198603071973946884729109451875269061101729243284709998497642457701233007325467833797523214390745983933621346078245066656977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G017082F00AtanH1 : Rat := ((164128433959664741363770359378239168657779037818234806596934966346957481431996324990865489176119797 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G017082F00AtanH2 : Rat := ((135709958553758080316971173814485946614741227567370374698399280445868723877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G017082F00AtanH3 : Rat := ((16033127664448350136646018718472753685662647837911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G017082F00AtanH4 : Rat := ((13260320050960986724979711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G017082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082F00AtanP1 : Rat := ((4207107199992688532025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G017082F00AtanP2 : Rat := ((17699750992230319740879669617563949450600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G017082F00AtanP3 : Rat := ((74464749837489911077611825925065086191320534448077414685797515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G017082F00AtanP4 : Rat := ((313281185186958188188277277715258427979392809856876062671427463410253996777173250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G017082F00AtanP5 : Rat := ((1318007529822294594273191801491660669626349648812074078283399901925249908823762820981749194568742289072265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G017082F00AtanP6 : Rat := ((5544998968359953738242719430669492282884198083019208191006013391452316031854751489692391493279752862004838628067419937422119140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G017082F00AtanH6_exact : hsum (-q11EdgeS002G017082F00AtanDown ^ 2) 6 0 = q11EdgeS002G017082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge8 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (-4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082F00AtanH5_exact : hsum (-q11EdgeS002G017082F00AtanDown ^ 2) 5 1 = q11EdgeS002G017082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge8 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (-4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4207107199992688532025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH6)) = q11EdgeS002G017082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F00AtanDown ^ 2) 5 0 q11EdgeS002G017082F00AtanH6 q11EdgeS002G017082F00AtanH5 q11EdgeS002G017082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d1d6d054f1a8a25d : q11EdgeS002G017082F00AtanH4 = N3.frac (13260320050960986724979711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanH4_exact : hsum (-q11EdgeS002G017082F00AtanDown ^ 2) 4 2 = q11EdgeS002G017082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge8 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (-4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F00AtanH4 = N3.frac (13260320050960986724979711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1d6d054f1a8a25d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4207107199992688532025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4207107199992688532025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH5) = N3.frac (-4207107199992688532025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4207107199992688532025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260320050960986724979711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH5)) = N3.frac (13260320050960986724979711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13260320050960986724979711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260320050960986724979711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH5)) = q11EdgeS002G017082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F00AtanDown ^ 2) 4 1 q11EdgeS002G017082F00AtanH5 q11EdgeS002G017082F00AtanH4 q11EdgeS002G017082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2b8117df8d176617 : q11EdgeS002G017082F00AtanH3 = N3.frac (16033127664448350136646018718472753685662647837911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanH3_exact : hsum (-q11EdgeS002G017082F00AtanDown ^ 2) 3 3 = q11EdgeS002G017082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge8 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (-4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F00AtanH3 = N3.frac (16033127664448350136646018718472753685662647837911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b8117df8d176617
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F00AtanH4 = N3.frac (13260320050960986724979711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1d6d054f1a8a25d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4207107199992688532025 : Int) * (13260320050960986724979711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6198620884511709084930634486622790078944304975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH4) = N3.frac (-6198620884511709084930634486622790078944304975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6198620884511709084930634486622790078944304975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16033127664448350136646018718472753685662647837911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH4)) = N3.frac (16033127664448350136646018718472753685662647837911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16033127664448350136646018718472753685662647837911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16033127664448350136646018718472753685662647837911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH4)) = q11EdgeS002G017082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F00AtanDown ^ 2) 3 2 q11EdgeS002G017082F00AtanH4 q11EdgeS002G017082F00AtanH3 q11EdgeS002G017082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6b36964e7fbc1fe0 : q11EdgeS002G017082F00AtanH2 = N3.frac (135709958553758080316971173814485946614741227567370374698399280445868723877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanH2_exact : hsum (-q11EdgeS002G017082F00AtanDown ^ 2) 2 4 = q11EdgeS002G017082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge8 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (-4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F00AtanH2 = N3.frac (135709958553758080316971173814485946614741227567370374698399280445868723877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b36964e7fbc1fe0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F00AtanH3 = N3.frac (16033127664448350136646018718472753685662647837911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b8117df8d176617
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4207107199992688532025 : Int) * (16033127664448350136646018718472753685662647837911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-67453086835502612188546748543755820795006498410457015392879410732599775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH3) = N3.frac (-67453086835502612188546748543755820795006498410457015392879410732599775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-67453086835502612188546748543755820795006498410457015392879410732599775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135709958553758080316971173814485946614741227567370374698399280445868723877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH3)) = N3.frac (135709958553758080316971173814485946614741227567370374698399280445868723877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135709958553758080316971173814485946614741227567370374698399280445868723877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135709958553758080316971173814485946614741227567370374698399280445868723877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH3)) = q11EdgeS002G017082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F00AtanDown ^ 2) 2 3 q11EdgeS002G017082F00AtanH3 q11EdgeS002G017082F00AtanH2 q11EdgeS002G017082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f9ff03d5b8bfe655 : q11EdgeS002G017082F00AtanH1 = N3.frac (164128433959664741363770359378239168657779037818234806596934966346957481431996324990865489176119797) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanH1_exact : hsum (-q11EdgeS002G017082F00AtanDown ^ 2) 1 5 = q11EdgeS002G017082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge8 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (-4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F00AtanH1 = N3.frac (164128433959664741363770359378239168657779037818234806596934966346957481431996324990865489176119797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9ff03d5b8bfe655
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F00AtanH2 = N3.frac (135709958553758080316971173814485946614741227567370374698399280445868723877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b36964e7fbc1fe0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4207107199992688532025 : Int) * (135709958553758080316971173814485946614741227567370374698399280445868723877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-114189268748444993548770665605448055543070134409152229662412485117812484370999120300863839332185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH2) = N3.frac (-114189268748444993548770665605448055543070134409152229662412485117812484370999120300863839332185) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-114189268748444993548770665605448055543070134409152229662412485117812484370999120300863839332185 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164128433959664741363770359378239168657779037818234806596934966346957481431996324990865489176119797 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH2)) = N3.frac (164128433959664741363770359378239168657779037818234806596934966346957481431996324990865489176119797) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164128433959664741363770359378239168657779037818234806596934966346957481431996324990865489176119797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164128433959664741363770359378239168657779037818234806596934966346957481431996324990865489176119797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH2)) = q11EdgeS002G017082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F00AtanDown ^ 2) 1 4 q11EdgeS002G017082F00AtanH2 q11EdgeS002G017082F00AtanH1 q11EdgeS002G017082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3302a8d6b10ab7d : q11EdgeS002G017082F00AtanH0 = N3.frac (198603071973946884729109451875269061101729243284709998497642457701233007325467833797523214390745983933621346078245066656977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanH0_exact : hsum (-q11EdgeS002G017082F00AtanDown ^ 2) 0 6 = q11EdgeS002G017082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge8 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (-4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F00AtanH0 = N3.frac (198603071973946884729109451875269061101729243284709998497642457701233007325467833797523214390745983933621346078245066656977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3302a8d6b10ab7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F00AtanH1 = N3.frac (164128433959664741363770359378239168657779037818234806596934966346957481431996324990865489176119797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9ff03d5b8bfe655
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4207107199992688532025 : Int) * (164128433959664741363770359378239168657779037818234806596934966346957481431996324990865489176119797 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-230168638745076674396324368962853221658102763140211990318312752396859569828938188959477811824629086943198163656490332975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH1) = N3.frac (-230168638745076674396324368962853221658102763140211990318312752396859569828938188959477811824629086943198163656490332975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-230168638745076674396324368962853221658102763140211990318312752396859569828938188959477811824629086943198163656490332975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198603071973946884729109451875269061101729243284709998497642457701233007325467833797523214390745983933621346078245066656977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH1)) = N3.frac (198603071973946884729109451875269061101729243284709998497642457701233007325467833797523214390745983933621346078245066656977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198603071973946884729109451875269061101729243284709998497642457701233007325467833797523214390745983933621346078245066656977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198603071973946884729109451875269061101729243284709998497642457701233007325467833797523214390745983933621346078245066656977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082F00AtanDown ^ 2)) * q11EdgeS002G017082F00AtanH1)) = q11EdgeS002G017082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F00AtanDown ^ 2) 0 5 q11EdgeS002G017082F00AtanH1 q11EdgeS002G017082F00AtanH0 q11EdgeS002G017082F00AtanH1_exact hBridge33
theorem q11EdgeS002G017082F00AtanP0_exact : (q11EdgeS002G017082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G017082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_09223f725dc22df3 : q11EdgeS002G017082F00AtanP1 = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanP1_exact : (q11EdgeS002G017082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G017082F00AtanP1 = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09223f725dc22df3
  have hBridge2 : q11EdgeS002G017082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge10 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4207107199992688532025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F00AtanP0 * (q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4207107199992688532025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4207107199992688532025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F00AtanP0 * (q11EdgeS002G017082F00AtanDown ^ 2)) = q11EdgeS002G017082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00AtanDown ^ 2) 0 q11EdgeS002G017082F00AtanP0 q11EdgeS002G017082F00AtanP1 q11EdgeS002G017082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0cc15983deb421f9 : q11EdgeS002G017082F00AtanP2 = N3.frac (17699750992230319740879669617563949450600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanP2_exact : (q11EdgeS002G017082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G017082F00AtanP2 = N3.frac (17699750992230319740879669617563949450600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0cc15983deb421f9
  have hBridge2 : q11EdgeS002G017082F00AtanP1 = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09223f725dc22df3
  have hBridge3 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge10 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4207107199992688532025 : Int) * (4207107199992688532025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17699750992230319740879669617563949450600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F00AtanP1 * (q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (17699750992230319740879669617563949450600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17699750992230319740879669617563949450600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17699750992230319740879669617563949450600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F00AtanP1 * (q11EdgeS002G017082F00AtanDown ^ 2)) = q11EdgeS002G017082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00AtanDown ^ 2) 1 q11EdgeS002G017082F00AtanP1 q11EdgeS002G017082F00AtanP2 q11EdgeS002G017082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8b82587d1c21510 : q11EdgeS002G017082F00AtanP3 = N3.frac (74464749837489911077611825925065086191320534448077414685797515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanP3_exact : (q11EdgeS002G017082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G017082F00AtanP3 = N3.frac (74464749837489911077611825925065086191320534448077414685797515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8b82587d1c21510
  have hBridge2 : q11EdgeS002G017082F00AtanP2 = N3.frac (17699750992230319740879669617563949450600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0cc15983deb421f9
  have hBridge3 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge10 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17699750992230319740879669617563949450600625 : Int) * (4207107199992688532025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (74464749837489911077611825925065086191320534448077414685797515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F00AtanP2 * (q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (74464749837489911077611825925065086191320534448077414685797515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74464749837489911077611825925065086191320534448077414685797515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (74464749837489911077611825925065086191320534448077414685797515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F00AtanP2 * (q11EdgeS002G017082F00AtanDown ^ 2)) = q11EdgeS002G017082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00AtanDown ^ 2) 2 q11EdgeS002G017082F00AtanP2 q11EdgeS002G017082F00AtanP3 q11EdgeS002G017082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c502b7b675b8de88 : q11EdgeS002G017082F00AtanP4 = N3.frac (313281185186958188188277277715258427979392809856876062671427463410253996777173250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanP4_exact : (q11EdgeS002G017082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G017082F00AtanP4 = N3.frac (313281185186958188188277277715258427979392809856876062671427463410253996777173250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c502b7b675b8de88
  have hBridge2 : q11EdgeS002G017082F00AtanP3 = N3.frac (74464749837489911077611825925065086191320534448077414685797515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8b82587d1c21510
  have hBridge3 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge10 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74464749837489911077611825925065086191320534448077414685797515625 : Int) * (4207107199992688532025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (313281185186958188188277277715258427979392809856876062671427463410253996777173250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F00AtanP3 * (q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (313281185186958188188277277715258427979392809856876062671427463410253996777173250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (313281185186958188188277277715258427979392809856876062671427463410253996777173250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (313281185186958188188277277715258427979392809856876062671427463410253996777173250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F00AtanP3 * (q11EdgeS002G017082F00AtanDown ^ 2)) = q11EdgeS002G017082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00AtanDown ^ 2) 3 q11EdgeS002G017082F00AtanP3 q11EdgeS002G017082F00AtanP4 q11EdgeS002G017082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_219fbacbeca63815 : q11EdgeS002G017082F00AtanP5 = N3.frac (1318007529822294594273191801491660669626349648812074078283399901925249908823762820981749194568742289072265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanP5_exact : (q11EdgeS002G017082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G017082F00AtanP5 = N3.frac (1318007529822294594273191801491660669626349648812074078283399901925249908823762820981749194568742289072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_219fbacbeca63815
  have hBridge2 : q11EdgeS002G017082F00AtanP4 = N3.frac (313281185186958188188277277715258427979392809856876062671427463410253996777173250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c502b7b675b8de88
  have hBridge3 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge10 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (313281185186958188188277277715258427979392809856876062671427463410253996777173250390625 : Int) * (4207107199992688532025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1318007529822294594273191801491660669626349648812074078283399901925249908823762820981749194568742289072265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F00AtanP4 * (q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (1318007529822294594273191801491660669626349648812074078283399901925249908823762820981749194568742289072265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1318007529822294594273191801491660669626349648812074078283399901925249908823762820981749194568742289072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1318007529822294594273191801491660669626349648812074078283399901925249908823762820981749194568742289072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F00AtanP4 * (q11EdgeS002G017082F00AtanDown ^ 2)) = q11EdgeS002G017082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00AtanDown ^ 2) 4 q11EdgeS002G017082F00AtanP4 q11EdgeS002G017082F00AtanP5 q11EdgeS002G017082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_595b05cd582b63ae : q11EdgeS002G017082F00AtanP6 = N3.frac (5544998968359953738242719430669492282884198083019208191006013391452316031854751489692391493279752862004838628067419937422119140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanP6_exact : (q11EdgeS002G017082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G017082F00AtanP6 = N3.frac (5544998968359953738242719430669492282884198083019208191006013391452316031854751489692391493279752862004838628067419937422119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_595b05cd582b63ae
  have hBridge2 : q11EdgeS002G017082F00AtanP5 = N3.frac (1318007529822294594273191801491660669626349648812074078283399901925249908823762820981749194568742289072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_219fbacbeca63815
  have hBridge3 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64862217045 : Int) * (64862217045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4207107199992688532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F00AtanDown ^ 2) = (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanDown) := pow_two q11EdgeS002G017082F00AtanDown
  have hBridge10 : (q11EdgeS002G017082F00AtanDown ^ 2) = N3.frac (4207107199992688532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1318007529822294594273191801491660669626349648812074078283399901925249908823762820981749194568742289072265625 : Int) * (4207107199992688532025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5544998968359953738242719430669492282884198083019208191006013391452316031854751489692391493279752862004838628067419937422119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F00AtanP5 * (q11EdgeS002G017082F00AtanDown ^ 2)) = N3.frac (5544998968359953738242719430669492282884198083019208191006013391452316031854751489692391493279752862004838628067419937422119140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5544998968359953738242719430669492282884198083019208191006013391452316031854751489692391493279752862004838628067419937422119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5544998968359953738242719430669492282884198083019208191006013391452316031854751489692391493279752862004838628067419937422119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F00AtanP5 * (q11EdgeS002G017082F00AtanDown ^ 2)) = q11EdgeS002G017082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F00AtanDown ^ 2) 5 q11EdgeS002G017082F00AtanP5 q11EdgeS002G017082F00AtanP6 q11EdgeS002G017082F00AtanP5_exact hBridge19
def q11EdgeS002G017082F00AtanSeries : QI := ⟨((202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295 : Rat) / (1001 * 2 ^ 520)), ((202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G017082F00AtanShifted : QI := ⟨((202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295 : Rat) / (1001 * 2 ^ 520)), ((202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G017082F00AtanPositive : QI := ⟨((495389908491844364459335089894070504011374065916928544916583005716920854749484930890296929088373993720919623208421004137199899156366090189239521027085217509840951351442437423 : Rat) / (95462799072265625 * 2 ^ 520)), ((495389908492142380597776953981939053002744876912294164821547755610261868526356487781442408483380260951927177127853318899012191243040278698503468107790425157981569342489201361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G017082F00AtanValue : QI := ⟨((207790211675 : Rat) / 137438953472), ((831160846701 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_317a7b1a3c945d00 : q11EdgeS002G017082F00AtanSeries.lo = N3.frac (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e6e7ea2b8a98fb9 : q11EdgeS002G017082F00AtanSeries.hi = N3.frac (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanSeries_exact : atser q11EdgeS002G017082F00AtanRatio = q11EdgeS002G017082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082F00AtanRatio q11EdgeS002G017082F00AtanDown q11EdgeS002G017082F00AtanUp q11EdgeS002G017082F00AtanH0 q11EdgeS002G017082F00AtanP6 q11EdgeS002G017082F00AtanSeries
    q11EdgeS002G017082F00AtanDown_exact q11EdgeS002G017082F00AtanUp_exact q11EdgeS002G017082F00AtanH0_exact q11EdgeS002G017082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F00AtanDown = N3.frac (64862217045) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082F00AtanUp = N3.frac (32431108523) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G017082F00AtanH0 = N3.frac (198603071973946884729109451875269061101729243284709998497642457701233007325467833797523214390745983933621346078245066656977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3302a8d6b10ab7d
  have hBridge7 : q11EdgeS002G017082F00AtanP6 = N3.frac (5544998968359953738242719430669492282884198083019208191006013391452316031854751489692391493279752862004838628067419937422119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_595b05cd582b63ae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (64862217045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64862217045 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (64862217045 : Int) * (198603071973946884729109451875269061101729243284709998497642457701233007325467833797523214390745983933621346078245066656977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (12881835560177899422601093297094684108953729002756468652435709012224607085262569591940937315238633449364630622172191066205334737572965 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanH0) = N3.frac (12881835560177899422601093297094684108953729002756468652435709012224607085262569591940937315238633449364630622172191066205334737572965) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64862217045 : Int) * (5544998968359953738242719430669492282884198083019208191006013391452316031854751489692391493279752862004838628067419937422119140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (359660926600064407056058384603123438112387394661564810589073857496556670226096025038964977322222989039317776933909020874233809483067626953125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanP6) = N3.frac (359660926600064407056058384603123438112387394661564810589073857496556670226096025038964977322222989039317776933909020874233809483067626953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (359660926600064407056058384603123438112387394661564810589073857496556670226096025038964977322222989039317776933909020874233809483067626953125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (359660926600064407056058384603123438112387394661564810589073857496556670226096025038964977322222989039317776933909020874233809483067626953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanP6) / (13 : Rat)) = N3.frac (359660926600064407056058384603123438112387394661564810589073857496556670226096025038964977322222989039317776933909020874233809483067626953125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((12881835560177899422601093297094684108953729002756468652435709012224607085262569591940937315238633449364630622172191066205334737572965 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (359660926600064407056058384603123438112387394661564810589073857496556670226096025038964977322222989039317776933909020874233809483067626953125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanH0) - ((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanP6) / (13 : Rat))) = N3.frac (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((12881835560177899422601093297094684108953729002756468652435709012224607085262569591940937315238633449364630622172191066205334737572965 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (359660926600064407056058384603123438112387394661564810589073857496556670226096025038964977322222989039317776933909020874233809483067626953125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (202451386965476284148757413331535638002501746721404954639958332734633563111317609531806285282185991741206327282386341861217926243714149752202442378383345104545 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanH0) + ((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanP6) / (13 : Rat))) = N3.frac (202451386965476284148757413331535638002501746721404954639958332734633563111317609531806285282185991741206327282386341861217926243714149752202442378383345104545) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32431108523 : Int) * 1099511627776 - (64862217045 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G017082F00AtanUp - q11EdgeS002G017082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((202451386965476284148757413331535638002501746721404954639958332734633563111317609531806285282185991741206327282386341861217926243714149752202442378383345104545 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanH0) + ((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G017082F00AtanUp - q11EdgeS002G017082F00AtanDown)) = N3.frac (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082F00AtanSeries.lo = N3.frac (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_317a7b1a3c945d00
  have hBridge52 : q11EdgeS002G017082F00AtanSeries.hi = N3.frac (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e6e7ea2b8a98fb9
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanH0) - ((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanP6) / (13 : Rat))) = q11EdgeS002G017082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanH0) + ((q11EdgeS002G017082F00AtanDown * q11EdgeS002G017082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G017082F00AtanUp - q11EdgeS002G017082F00AtanDown)) = q11EdgeS002G017082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2e19d925caf6c6fb : q11EdgeS002G017082F00AtanShifted.lo = N3.frac (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82ca64318e08220a : q11EdgeS002G017082F00AtanShifted.hi = N3.frac (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanShifted_exact : atanS q11EdgeS002G017082F00AtanReduced = q11EdgeS002G017082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082F00AtanReduced q11EdgeS002G017082F00AtanRatio q11EdgeS002G017082F00AtanIndex q11EdgeS002G017082F00AtanSeries q11EdgeS002G017082F00AtanShifted
    q11EdgeS002G017082F00AtanIndex_exact q11EdgeS002G017082F00AtanRatio_exact q11EdgeS002G017082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F00AtanSeries.lo = N3.frac (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_317a7b1a3c945d00
  have hBridge5 : q11EdgeS002G017082F00AtanSeries.hi = N3.frac (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e6e7ea2b8a98fb9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082F00AtanSeries.lo) = N3.frac (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082F00AtanSeries.hi) = N3.frac (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082F00AtanShifted.lo = N3.frac (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e19d925caf6c6fb
  have hBridge17 : q11EdgeS002G017082F00AtanShifted.hi = N3.frac (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82ca64318e08220a
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082F00AtanSeries.lo) = q11EdgeS002G017082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082F00AtanSeries.hi) = q11EdgeS002G017082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c758f4a733a9491b : q11EdgeS002G017082F00AtanPositive.lo = N3.frac (495389908491844364459335089894070504011374065916928544916583005716920854749484930890296929088373993720919623208421004137199899156366090189239521027085217509840951351442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_613f4d5771c89e72 : q11EdgeS002G017082F00AtanPositive.hi = N3.frac (495389908492142380597776953981939053002744876912294164821547755610261868526356487781442408483380260951927177127853318899012191243040278698503468107790425157981569342489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F00AtanPositive_exact : atanP q11EdgeS002G017082F00AtanMagnitude = q11EdgeS002G017082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082F00AtanMagnitude q11EdgeS002G017082F00AtanReduced q11EdgeS002G017082F00AtanShifted q11EdgeS002G017082F00AtanPositive
    q11EdgeS002G017082F00AtanReduced_exact q11EdgeS002G017082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F00AtanMagnitude = N3.frac (908863592662373239989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (908863592662373239989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 855248054524873239988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082F00AtanShifted.lo = N3.frac (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e19d925caf6c6fb
  have hBridge24 : q11EdgeS002G017082F00AtanShifted.hi = N3.frac (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82ca64318e08220a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (202451386968601154447623721555148616829524706193459301380765968856643579227902606642364870667926418150372882745517328619270454273232493175857409951974941570721 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495389908491844364459335089894070504011374065916928544916583005716920854749484930890296929088373993720919623208421004137199899156366090189239521027085217509840951351442437423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082F00AtanShifted.hi) = N3.frac (495389908491844364459335089894070504011374065916928544916583005716920854749484930890296929088373993720919623208421004137199899156366090189239521027085217509840951351442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (202451386965476228760974716921616951369510517840395485332299554853652732393943555062079070463398135740599819660046029806280278421724935120195781985968794323295 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495389908492142380597776953981939053002744876912294164821547755610261868526356487781442408483380260951927177127853318899012191243040278698503468107790425157981569342489201361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082F00AtanShifted.lo) = N3.frac (495389908492142380597776953981939053002744876912294164821547755610261868526356487781442408483380260951927177127853318899012191243040278698503468107790425157981569342489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082F00AtanPositive.lo = N3.frac (495389908491844364459335089894070504011374065916928544916583005716920854749484930890296929088373993720919623208421004137199899156366090189239521027085217509840951351442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c758f4a733a9491b
  have hBridge46 : q11EdgeS002G017082F00AtanPositive.hi = N3.frac (495389908492142380597776953981939053002744876912294164821547755610261868526356487781442408483380260951927177127853318899012191243040278698503468107790425157981569342489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_613f4d5771c89e72
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (495389908491844364459335089894070504011374065916928544916583005716920854749484930890296929088373993720919623208421004137199899156366090189239521027085217509840951351442437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495389908491844364459335089894070504011374065916928544916583005716920854749484930890296929088373993720919623208421004137199899156366090189239521027085217509840951351442437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082F00AtanShifted.hi) = q11EdgeS002G017082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (495389908492142380597776953981939053002744876912294164821547755610261868526356487781442408483380260951927177127853318899012191243040278698503468107790425157981569342489201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495389908492142380597776953981939053002744876912294164821547755610261868526356487781442408483380260951927177127853318899012191243040278698503468107790425157981569342489201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082F00AtanShifted.lo) = q11EdgeS002G017082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082F00AtanValue_exact : atanI q11EdgeS002G017082F00AtanArgument = q11EdgeS002G017082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082F00AtanArgument q11EdgeS002G017082F00AtanMagnitude q11EdgeS002G017082F00AtanPositive q11EdgeS002G017082F00AtanValue
    q11EdgeS002G017082F00AtanMagnitude_exact q11EdgeS002G017082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F00AtanArgument = N3.frac (908863592662373239989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (908863592662373239989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908863592662373239989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082F00AtanPositive.lo = N3.frac (495389908491844364459335089894070504011374065916928544916583005716920854749484930890296929088373993720919623208421004137199899156366090189239521027085217509840951351442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c758f4a733a9491b
  have hBridge10 : q11EdgeS002G017082F00AtanPositive.hi = N3.frac (495389908492142380597776953981939053002744876912294164821547755610261868526356487781442408483380260951927177127853318899012191243040278698503468107790425157981569342489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_613f4d5771c89e72
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1662321693400 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (495389908491844364459335089894070504011374065916928544916583005716920854749484930890296929088373993720919623208421004137199899156366090189239521027085217509840951351442437423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66728921970212313759435496080442593794808574515391007911659442285254342053418587534522138718054603300866428689437237442298994527928827702143658763469879288901416527748661248 rfl
  have hInt13 : (495389908491844364459335089894070504011374065916928544916583005716920854749484930890296929088373993720919623208421004137199899156366090189239521027085217509840951351442437423 : Int) * 1099511627776 < ((1662321693400 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 260937477880191487428884792572000081342077294293519777515618023661168650966689335409293197523768402829937328391731525665723652852314300142494526848226658311098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G017082F00AtanPositive.lo) = N3.frac (1662321693400) 1099511627776 := root129_rdn_cert (1662321693400 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1662321693402 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (495389908492142380597776953981939053002744876912294164821547755610261868526356487781442408483380260951927177127853318899012191243040278698503468107790425157981569342489201361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66734731601540264167221003245323293785614239681578801612482417208918527292066755417915371362995427677175833224095470318977033132363010194411576358948888767319828135344603135 rfl
  have hInt17 : (495389908492142380597776953981939053002744876912294164821547755610261868526356487781442408483380260951927177127853318899012191243040278698503468107790425157981569342489201361 : Int) * 1099511627776 ≤ (1662321693402 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 260931668248863537021099285407119381351271629127331983814795048737504465728041167525899964878827578453627923857073292789045614247880117650226609252747648832680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G017082F00AtanPositive.hi) = N3.frac (1662321693402) 1099511627776 := root129_rup_cert (1662321693402 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082F00AtanValue.lo = N3.frac (207790211675) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G017082F00AtanValue.hi = N3.frac (831160846701) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662321693400 : Int) * 137438953472 = (207790211675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082F00AtanPositive.lo) = q11EdgeS002G017082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662321693402 : Int) * 549755813888 = (831160846701 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082F00AtanPositive.hi) = q11EdgeS002G017082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082F00 : EV := ⟨⟨((486269180813 : Rat) / 1099511627776), ((30391823801 : Rat) / 68719476736)⟩, ⟨((2339167109769 : Rat) / 2199023255552), ((1169583554885 : Rat) / 1099511627776)⟩, ⟨((207790211675 : Rat) / 137438953472), ((831160846701 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G017082F00AtU_exact : edge q11EdgeS002G017082F00U q11EdgeS002G017082Y = q11EdgeS002G017082F00 := by
  refine q11Edge082_exact q11EdgeS002G017082F00U q11EdgeS002G017082Y q11EdgeS002G017082F00LogArgument q11EdgeS002G017082F00AtanArgument q11EdgeS002G017082F00LogValue q11EdgeS002G017082F00AtanValue q11EdgeS002G017082F00
    q11EdgeS002G017082F00LogArgument_exact q11EdgeS002G017082F00AtanArgument_exact q11EdgeS002G017082F00LogValue_exact q11EdgeS002G017082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F00U = N3.frac (908863592662373239989) (314254124249208805000) := rfl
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
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (908863592662373239989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908863592662373239989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082F00LogValue.lo = N3.frac (2339167109769) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G017082F00LogValue.hi = N3.frac (1169583554885) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2339167109769 : Int) * (2199023255552 : Int) = (2339167109769 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.lo) = N3.frac (2339167109769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1169583554885 : Int) * (1099511627776 : Int) = (1169583554885 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.hi) = N3.frac (1169583554885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082F00AtanValue.lo = N3.frac (207790211675) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G017082F00AtanValue.hi = N3.frac (831160846701) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2339167109769 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (140143854217 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.lo) - (1 : Rat)) = N3.frac (140143854217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691052127377137854131323535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908863592662373239989 : Int) * (140143854217 : Int) * (691052127377137854131323535360000 : Int) = (127371646833214506246260370683613 : Int) * 314254124249208805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.lo) - (1 : Rat))) = N3.frac (127371646833214506246260370683613) (691052127377137854131323535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269942237256694474270048256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (207790211675 : Int) * (269942237256694474270048256 : Int) = (69629900116626001595703125 : Int) * 62850824849841761 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082F00AtanValue.lo) = N3.frac (69629900116626001595703125) (269942237256694474270048256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691052127377137854131323535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269942237256694474270048256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691052127377137854131323535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((127371646833214506246260370683613 : Int) * 269942237256694474270048256 + (69629900116626001595703125 : Int) * 691052127377137854131323535360000) * (691052127377137854131323535360000 : Int) = (305624191131777070331260370683613 : Int) * 691052127377137854131323535360000 * 269942237256694474270048256 := rfl
  have hBridge57 : ((q11EdgeS002G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F00AtanValue.lo)) = N3.frac (305624191131777070331260370683613) (691052127377137854131323535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1169583554885 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (70071927109 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.hi) - (1 : Rat)) = N3.frac (70071927109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908863592662373239989 : Int) * (70071927109 : Int) * (345526063688568927065661767680000 : Int) = (63685823417061684919461371961801 : Int) * 314254124249208805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.hi) - (1 : Rat))) = N3.frac (63685823417061684919461371961801) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (831160846701 : Int) * (1079768949026777897080193024 : Int) = (278519600466839103496171875 : Int) * 62850824849841761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082F00AtanValue.hi) = N3.frac (278519600466839103496171875) (1079768949026777897080193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((63685823417061684919461371961801 : Int) * 1079768949026777897080193024 + (278519600466839103496171875 : Int) * 345526063688568927065661767680000) * (345526063688568927065661767680000 : Int) = (152812095566450198038236371961801 : Int) * 345526063688568927065661767680000 * 1079768949026777897080193024 := rfl
  have hBridge77 : ((q11EdgeS002G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F00AtanValue.hi)) = N3.frac (152812095566450198038236371961801) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691052127377137854131323535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (486269180813 : Int) * 691052127377137854131323535360000 ≤ (305624191131777070331260370683613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 261795686465142445046240471154688 rfl
  have hInt80 : (305624191131777070331260370683613 : Int) * 1099511627776 < ((486269180813 : Int)+1) * 691052127377137854131323535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429256440911995409085083064205311 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F00AtanValue.lo))) = N3.frac (486269180813) 1099511627776 := root129_rdn_cert (486269180813 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345526063688568927065661767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((486269180816 : Int)-1) * 345526063688568927065661767680000 < (152812095566450198038236371961801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57400575176005738349980943384575 rfl
  have hInt84 : (152812095566450198038236371961801 : Int) * 1099511627776 ≤ (486269180816 : Int) * 345526063688568927065661767680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288125488512563188715680824295424 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F00AtanValue.hi))) = N3.frac (486269180816) 1099511627776 := root129_rup_cert (486269180816 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082F00.g.lo = N3.frac (486269180813) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (486269180813 : Int) * 1099511627776 = (486269180813 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F00AtanValue.lo))) = q11EdgeS002G017082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082F00.g.hi = N3.frac (30391823801) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (486269180816 : Int) * 68719476736 = (30391823801 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F00AtanValue.hi))) = q11EdgeS002G017082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082F00.l.lo = N3.frac (2339167109769) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2339167109769 : Int) * 2199023255552 = (2339167109769 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.lo) = q11EdgeS002G017082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082F00.l.hi = N3.frac (1169583554885) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1169583554885 : Int) * 1099511627776 = (1169583554885 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F00LogValue.hi) = q11EdgeS002G017082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082F00.a.lo = N3.frac (207790211675) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (207790211675 : Int) * 137438953472 = (207790211675 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G017082F00AtanValue.lo = q11EdgeS002G017082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082F00.a.hi = N3.frac (831160846701) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (831160846701 : Int) * 549755813888 = (831160846701 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G017082F00AtanValue.hi = q11EdgeS002G017082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082F00_exact : edge (q11EdgeS002G017082X + frequencyEdge 0) q11EdgeS002G017082Y = q11EdgeS002G017082F00 := by
  rw [q11EdgeS002G017082F00U_exact]
  exact q11EdgeS002G017082F00AtU_exact

end Li2Lean.P0.Q11Data
end
