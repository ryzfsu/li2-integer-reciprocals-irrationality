/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G002.Coordinates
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
def q11EdgeS001G002082F00U : Rat := ((3633464938214841050709 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082F00LogArgument : Rat := ((13210780230580089107210244759153747109402681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082F00AtanArgument : Rat := ((3633464938214841050709 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082F00U_exact : q11EdgeS001G002082X + frequencyEdge 0 = q11EdgeS001G002082F00U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 2 + (1 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (3633464938214841050709 : Int) * 1251329154416355205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G002082X + frequencyEdge 0) = N3.frac (3633464938214841050709) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082F00U = N3.frac (3633464938214841050709) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633464938214841050709 : Int) * 1251329154416355205000 = (3633464938214841050709 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X + frequencyEdge 0) = q11EdgeS001G002082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082F00LogArgument_exact : q11EdgeS001G002082F00U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082F00LogArgument := by
  have hBridge1 : q11EdgeS001G002082F00U = N3.frac (3633464938214841050709) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633464938214841050709 : Int) * (3633464938214841050709 : Int) * (1565824652692350529045644796730592025000000 : Int) = (13202067457236578694034619759153747109402681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082F00U * q11EdgeS001G002082F00U) = N3.frac (13202067457236578694034619759153747109402681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00U ^ 2) = (q11EdgeS001G002082F00U * q11EdgeS001G002082F00U) := pow_two q11EdgeS001G002082F00U
  have hBridge8 : (q11EdgeS001G002082F00U ^ 2) = N3.frac (13202067457236578694034619759153747109402681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt10 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18668447545000000 : Int) * (18668447545000000 : Int) * (62632986107694021161825791869223681 : Int) = (348510933740416527025000000000000 : Int) * 250265830883271041 * 250265830883271041 := rfl
  have hBridge14 : (q11EdgeS001G002082Y * q11EdgeS001G002082Y) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G002082Y ^ 2) = (q11EdgeS001G002082Y * q11EdgeS001G002082Y) := pow_two q11EdgeS001G002082Y
  have hBridge16 : (q11EdgeS001G002082Y ^ 2) = N3.frac (348510933740416527025000000000000) (62632986107694021161825791869223681) := hBridge15.trans hBridge14
  have hInt17 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62632986107694021161825791869223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13202067457236578694034619759153747109402681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (13210780230580089107210244759153747109402681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082F00U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (13210780230580089107210244759153747109402681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082F00LogArgument = N3.frac (13210780230580089107210244759153747109402681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13210780230580089107210244759153747109402681 : Int) * 1565824652692350529045644796730592025000000 = (13210780230580089107210244759153747109402681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082F00U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082F00AtanArgument_exact : q11EdgeS001G002082F00U / q11EdgeS001G002082Y = q11EdgeS001G002082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G002082F00U = N3.frac (3633464938214841050709) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633464938214841050709 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (3633464938214841050709 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082F00U / q11EdgeS001G002082Y) = N3.frac (3633464938214841050709) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082F00AtanArgument = N3.frac (3633464938214841050709) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3633464938214841050709 : Int) * 93342237725000000000 = (3633464938214841050709 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082F00U / q11EdgeS001G002082Y) = q11EdgeS001G002082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082F00LogK : Int := 3
def q11EdgeS001G002082F00LogDown : Rat := ((1159565220995 : Rat) / 1099511627776)
def q11EdgeS001G002082F00LogUp : Rat := ((289891305249 : Rat) / 274877906944)
def q11EdgeS001G002082F00LogY : Rat := ((60053593219 : Rat) / 2259076848771)
theorem q11EdgeS001G002082F00LogK_exact : logRed q11EdgeS001G002082F00LogArgument = q11EdgeS001G002082F00LogK := by
  have hBridge1 : q11EdgeS001G002082F00LogArgument = N3.frac (13210780230580089107210244759153747109402681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-132902386165402569702975087783536155092279 : Int) * 13210780230580089107210244759153747109402681 + (1121290441258485802751892475286306549583205 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082F00LogArgument.num = (13210780230580089107210244759153747109402681 : Int) ∧ q11EdgeS001G002082F00LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (-132902386165402569702975087783536155092279) (1121290441258485802751892475286306549583205) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13210780230580089107210244759153747109402681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13210780230580089107210244759153747109402681 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13210780230580089107210244759153747109402681 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565824652692350529045644796730592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565824652692350529045644796730592025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565824652692350529045644796730592025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12526597221538804232365158373844736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13210780230580089107210244759153747109402681 : Int) * 1 * (12526597221538804232365158373844736200000000 : Int) = (13210780230580089107210244759153747109402681 : Int) * 1565824652692350529045644796730592025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082F00LogArgument / pow2z (3 : Int)) = N3.frac (13210780230580089107210244759153747109402681) (12526597221538804232365158373844736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12526597221538804232365158373844736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12526597221538804232365158373844736199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13210780230580089107210244759153747109402681 : Int) * 3 ≤ (4 : Int) * 12526597221538804232365158373844736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10474048194414949607829899217917703471791957 rfl
  have hBridge42 : (q11EdgeS001G002082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12526597221538804232365158373844736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12526597221538804232365158373844736199999999 rfl
  have hInt45 : (2 : Int) * 12526597221538804232365158373844736200000000 ≤ (13210780230580089107210244759153747109402681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14579146248662658856900417529771768928208043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G002082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G002082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13210780230580089107210244759153747109402681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G002082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G002082F00LogDown_exact : rdn (q11EdgeS001G002082F00LogArgument / pow2z q11EdgeS001G002082F00LogK) = q11EdgeS001G002082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G002082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F00LogArgument = N3.frac (13210780230580089107210244759153747109402681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12526597221538804232365158373844736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13210780230580089107210244759153747109402681 : Int) * 1 * (12526597221538804232365158373844736200000000 : Int) = (13210780230580089107210244759153747109402681 : Int) * 1565824652692350529045644796730592025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F00LogArgument / pow2z q11EdgeS001G002082F00LogK) = N3.frac (13210780230580089107210244759153747109402681) (12526597221538804232365158373844736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12526597221538804232365158373844736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159565220995 : Int) * 12526597221538804232365158373844736200000000 ≤ (13210780230580089107210244759153747109402681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7117883333316592095063200938720022368467456 rfl
  have hInt18 : (13210780230580089107210244759153747109402681 : Int) * 1099511627776 < ((1159565220995 : Int)+1) * 12526597221538804232365158373844736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5408713888222212137301957435124713831532543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082F00LogArgument / pow2z q11EdgeS001G002082F00LogK)) = N3.frac (1159565220995) 1099511627776 := root129_rdn_cert (1159565220995 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082F00LogDown = N3.frac (1159565220995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159565220995 : Int) * 1099511627776 = (1159565220995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082F00LogArgument / pow2z q11EdgeS001G002082F00LogK)) = q11EdgeS001G002082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082F00LogUp_exact : rup (q11EdgeS001G002082F00LogArgument / pow2z q11EdgeS001G002082F00LogK) = q11EdgeS001G002082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G002082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F00LogArgument = N3.frac (13210780230580089107210244759153747109402681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12526597221538804232365158373844736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13210780230580089107210244759153747109402681 : Int) * 1 * (12526597221538804232365158373844736200000000 : Int) = (13210780230580089107210244759153747109402681 : Int) * 1565824652692350529045644796730592025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F00LogArgument / pow2z q11EdgeS001G002082F00LogK) = N3.frac (13210780230580089107210244759153747109402681) (12526597221538804232365158373844736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12526597221538804232365158373844736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159565220996 : Int)-1) * 12526597221538804232365158373844736200000000 < (13210780230580089107210244759153747109402681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7117883333316592095063200938720022368467455 rfl
  have hInt18 : (13210780230580089107210244759153747109402681 : Int) * 1099511627776 ≤ (1159565220996 : Int) * 12526597221538804232365158373844736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5408713888222212137301957435124713831532544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082F00LogArgument / pow2z q11EdgeS001G002082F00LogK)) = N3.frac (1159565220996) 1099511627776 := root129_rup_cert (1159565220996 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082F00LogUp = N3.frac (289891305249) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159565220996 : Int) * 274877906944 = (289891305249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082F00LogArgument / pow2z q11EdgeS001G002082F00LogK)) = q11EdgeS001G002082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082F00LogY_exact : logCoordinate q11EdgeS001G002082F00LogDown = q11EdgeS001G002082F00LogY := by
  have hBridge1 : q11EdgeS001G002082F00LogDown = N3.frac (1159565220995) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1159565220995 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60053593219 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082F00LogDown - (1 : Rat)) = N3.frac (60053593219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1159565220995 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259076848771 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082F00LogDown + (1 : Rat)) = N3.frac (2259076848771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60053593219 : Int) * 1099511627776 * (2259076848771 : Int) = (60053593219 : Int) * 1099511627776 * (2259076848771 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082F00LogDown - (1 : Rat)) / (q11EdgeS001G002082F00LogDown + (1 : Rat))) = N3.frac (60053593219) (2259076848771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082F00LogDown = ((q11EdgeS001G002082F00LogDown - (1 : Rat)) / (q11EdgeS001G002082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082F00LogDown = N3.frac (60053593219) (2259076848771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt23 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60053593219 : Int) * 2259076848771 = (60053593219 : Int) * 2259076848771 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082F00LogDown = q11EdgeS001G002082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082F00LogH0 : Rat := ((148125763283627902924789587308036098067966568223875786359092875206041306567021773667506110966148818394563853114405657463707788 : Rat) / 148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265)
def q11EdgeS001G002082F00LogH1 : Rat := ((9676742843532668300673847222985005011159014935644364070741757553887643265817707131215967944317036243 : Rat) / 29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665)
def q11EdgeS001G002082F00LogH2 : Rat := ((1137767505872540468683978524311266742219139650077584623141076164615498343008 : Rat) / 5685965882883423883881636886132981060126948821440139925410851497400011834065)
def q11EdgeS001G002082F00LogH3 : Rat := ((31850259094573825693790920409063345404275194985199 : Rat) / 222829268891941743075710880766635773725582670323893)
def q11EdgeS001G002082F00LogH4 : Rat := ((693458866687788219152500 : Rat) / 6237523366131580849590539)
def q11EdgeS001G002082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082F00LogP1 : Rat := ((3606434058513122781961 : Rat) / 5103428208653111604210441)
def q11EdgeS001G002082F00LogP2 : Rat := ((13006366618403434317863011844843395947005521 : Rat) / 26044979480876307632225947102593791734159013414481)
def q11EdgeS001G002082F00LogP3 : Rat := ((46906603550118298130547018013119041813988212269140323062946206681 : Rat) / 132918682976495623259570732403108648158811790631068206048565359679480796121)
def q11EdgeS001G002082F00LogP4 : Rat := ((169165572612319187212980915960249074643897611068217438839334352636206787587046804481441 : Rat) / 678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361)
def q11EdgeS001G002082F00LogP5 : Rat := ((610084482596942656362631246505901182767861517293009820383073116563091856622822656343072310081410247914085801 : Rat) / 3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201)
def q11EdgeS001G002082F00LogP6 : Rat := ((2200229456607970529520564231599858105965591659498271997374161203291193777792324608375573015141431797326342543460420861527169035761 : Rat) / 17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641)
theorem q11EdgeS001G002082F00LogH6_exact : hsum (q11EdgeS001G002082F00LogY ^ 2) 6 0 = q11EdgeS001G002082F00LogH6 := by
  have hBridge1 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt2 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge6 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge8 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082F00LogH5_exact : hsum (q11EdgeS001G002082F00LogY ^ 2) 5 1 = q11EdgeS001G002082F00LogH5 := by
  have hBridge1 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt2 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge6 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge8 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3606434058513122781961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5103428208653111604210441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH6)) = q11EdgeS001G002082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 5 0 q11EdgeS001G002082F00LogH6 q11EdgeS001G002082F00LogH5 q11EdgeS001G002082F00LogH6_exact hBridge32
theorem q11EdgeS001G002082F00LogH4_exact : hsum (q11EdgeS001G002082F00LogY ^ 2) 4 2 = q11EdgeS001G002082F00LogH4 := by
  have hBridge1 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt2 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge6 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge8 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F00LogH4 = N3.frac (693458866687788219152500) (6237523366131580849590539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56137710295184227646314851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3606434058513122781961 : Int) * (1 : Int) * (56137710295184227646314851 : Int) = (3606434058513122781961 : Int) * 5103428208653111604210441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH5) = N3.frac (3606434058513122781961) (56137710295184227646314851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56137710295184227646314851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6237523366131580849590539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56137710295184227646314851 + (3606434058513122781961 : Int) * 9) * (6237523366131580849590539 : Int) = (693458866687788219152500 : Int) * 9 * 56137710295184227646314851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH5)) = N3.frac (693458866687788219152500) (6237523366131580849590539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6237523366131580849590539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6237523366131580849590539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (693458866687788219152500 : Int) * 6237523366131580849590539 = (693458866687788219152500 : Int) * 6237523366131580849590539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH5)) = q11EdgeS001G002082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 4 1 q11EdgeS001G002082F00LogH5 q11EdgeS001G002082F00LogH4 q11EdgeS001G002082F00LogH5_exact hBridge32
theorem q11EdgeS001G002082F00LogH3_exact : hsum (q11EdgeS001G002082F00LogY ^ 2) 3 3 = q11EdgeS001G002082F00LogH3 := by
  have hBridge1 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt2 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge6 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge8 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F00LogH3 = N3.frac (31850259094573825693790920409063345404275194985199) (222829268891941743075710880766635773725582670323893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F00LogH4 = N3.frac (693458866687788219152500) (6237523366131580849590539) := rfl
  have hInt19 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6237523366131580849590539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31832752698848820439387268680947967675083238617699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3606434058513122781961 : Int) * (693458866687788219152500 : Int) * (31832752698848820439387268680947967675083238617699 : Int) = (2500913675000750629093104016482532741708052500 : Int) * 5103428208653111604210441 * 6237523366131580849590539 := rfl
  have hBridge23 : ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH4) = N3.frac (2500913675000750629093104016482532741708052500) (31832752698848820439387268680947967675083238617699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31832752698848820439387268680947967675083238617699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (222829268891941743075710880766635773725582670323893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31832752698848820439387268680947967675083238617699 + (2500913675000750629093104016482532741708052500 : Int) * 7) * (222829268891941743075710880766635773725582670323893 : Int) = (31850259094573825693790920409063345404275194985199 : Int) * 7 * 31832752698848820439387268680947967675083238617699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH4)) = N3.frac (31850259094573825693790920409063345404275194985199) (222829268891941743075710880766635773725582670323893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (222829268891941743075710880766635773725582670323893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (222829268891941743075710880766635773725582670323893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31850259094573825693790920409063345404275194985199 : Int) * 222829268891941743075710880766635773725582670323893 = (31850259094573825693790920409063345404275194985199 : Int) * 222829268891941743075710880766635773725582670323893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH4)) = q11EdgeS001G002082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 3 2 q11EdgeS001G002082F00LogH4 q11EdgeS001G002082F00LogH3 q11EdgeS001G002082F00LogH4_exact hBridge32
theorem q11EdgeS001G002082F00LogH2_exact : hsum (q11EdgeS001G002082F00LogY ^ 2) 2 4 = q11EdgeS001G002082F00LogH2 := by
  have hBridge1 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt2 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge6 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge8 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F00LogH2 = N3.frac (1137767505872540468683978524311266742219139650077584623141076164615498343008) (5685965882883423883881636886132981060126948821440139925410851497400011834065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F00LogH3 = N3.frac (31850259094573825693790920409063345404275194985199) (222829268891941743075710880766635773725582670323893) := rfl
  have hInt19 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (222829268891941743075710880766635773725582670323893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1137193176576684776776327377226596212025389764288027985082170299480002366813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3606434058513122781961 : Int) * (31850259094573825693790920409063345404275194985199 : Int) * (1137193176576684776776327377226596212025389764288027985082170299480002366813 : Int) = (114865859171138381530229416934106038749977157911327611781173027099195239 : Int) * 5103428208653111604210441 * 222829268891941743075710880766635773725582670323893 := rfl
  have hBridge23 : ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH3) = N3.frac (114865859171138381530229416934106038749977157911327611781173027099195239) (1137193176576684776776327377226596212025389764288027985082170299480002366813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1137193176576684776776327377226596212025389764288027985082170299480002366813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5685965882883423883881636886132981060126948821440139925410851497400011834065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1137193176576684776776327377226596212025389764288027985082170299480002366813 + (114865859171138381530229416934106038749977157911327611781173027099195239 : Int) * 5) * (5685965882883423883881636886132981060126948821440139925410851497400011834065 : Int) = (1137767505872540468683978524311266742219139650077584623141076164615498343008 : Int) * 5 * 1137193176576684776776327377226596212025389764288027985082170299480002366813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH3)) = N3.frac (1137767505872540468683978524311266742219139650077584623141076164615498343008) (5685965882883423883881636886132981060126948821440139925410851497400011834065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5685965882883423883881636886132981060126948821440139925410851497400011834065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5685965882883423883881636886132981060126948821440139925410851497400011834065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1137767505872540468683978524311266742219139650077584623141076164615498343008 : Int) * 5685965882883423883881636886132981060126948821440139925410851497400011834065 = (1137767505872540468683978524311266742219139650077584623141076164615498343008 : Int) * 5685965882883423883881636886132981060126948821440139925410851497400011834065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH3)) = q11EdgeS001G002082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 2 3 q11EdgeS001G002082F00LogH3 q11EdgeS001G002082F00LogH2 q11EdgeS001G002082F00LogH3_exact hBridge32
theorem q11EdgeS001G002082F00LogH1_exact : hsum (q11EdgeS001G002082F00LogY ^ 2) 1 5 = q11EdgeS001G002082F00LogH1 := by
  have hBridge1 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt2 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge6 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge8 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F00LogH1 = N3.frac (9676742843532668300673847222985005011159014935644364070741757553887643265817707131215967944317036243) (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F00LogH2 = N3.frac (1137767505872540468683978524311266742219139650077584623141076164615498343008) (5685965882883423883881636886132981060126948821440139925410851497400011834065) := rfl
  have hInt19 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5685965882883423883881636886132981060126948821440139925410851497400011834065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3606434058513122781961 : Int) * (1137767505872540468683978524311266742219139650077584623141076164615498343008 : Int) * (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 : Int) = (4103283483848259381083328958986411233205988395761425915220842310154892478625509866124650772878688 : Int) * 5103428208653111604210441 * 5685965882883423883881636886132981060126948821440139925410851497400011834065 := rfl
  have hBridge23 : ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH2) = N3.frac (4103283483848259381083328958986411233205988395761425915220842310154892478625509866124650772878688) (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 + (4103283483848259381083328958986411233205988395761425915220842310154892478625509866124650772878688 : Int) * 3) * (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 : Int) = (9676742843532668300673847222985005011159014935644364070741757553887643265817707131215967944317036243 : Int) * 3 * 29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH2)) = N3.frac (9676742843532668300673847222985005011159014935644364070741757553887643265817707131215967944317036243) (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9676742843532668300673847222985005011159014935644364070741757553887643265817707131215967944317036243 : Int) * 29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 = (9676742843532668300673847222985005011159014935644364070741757553887643265817707131215967944317036243 : Int) * 29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH2)) = q11EdgeS001G002082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 1 4 q11EdgeS001G002082F00LogH2 q11EdgeS001G002082F00LogH1 q11EdgeS001G002082F00LogH2_exact hBridge32
theorem q11EdgeS001G002082F00LogH0_exact : hsum (q11EdgeS001G002082F00LogY ^ 2) 0 6 = q11EdgeS001G002082F00LogH0 := by
  have hBridge1 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt2 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge6 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge8 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F00LogH0 = N3.frac (148125763283627902924789587308036098067966568223875786359092875206041306567021773667506110966148818394563853114405657463707788) (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F00LogH1 = N3.frac (9676742843532668300673847222985005011159014935644364070741757553887643265817707131215967944317036243) (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665) := rfl
  have hInt19 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3606434058513122781961 : Int) * (9676742843532668300673847222985005011159014935644364070741757553887643265817707131215967944317036243 : Int) * (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 : Int) = (34898534966389337203361827470289045393519301591551952353196781237228892220060740100865071048485092992668920071174623612523 : Int) * 5103428208653111604210441 * 29017918680146460123878291682078055799777426841745807934479610134732465120017244864049529880632472665 := rfl
  have hBridge23 : ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH1) = N3.frac (34898534966389337203361827470289045393519301591551952353196781237228892220060740100865071048485092992668920071174623612523) (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 + (34898534966389337203361827470289045393519301591551952353196781237228892220060740100865071048485092992668920071174623612523 : Int) * 1) * (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 : Int) = (148125763283627902924789587308036098067966568223875786359092875206041306567021773667506110966148818394563853114405657463707788 : Int) * 1 * 148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH1)) = N3.frac (148125763283627902924789587308036098067966568223875786359092875206041306567021773667506110966148818394563853114405657463707788) (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148125763283627902924789587308036098067966568223875786359092875206041306567021773667506110966148818394563853114405657463707788 : Int) * 148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 = (148125763283627902924789587308036098067966568223875786359092875206041306567021773667506110966148818394563853114405657463707788 : Int) * 148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082F00LogY ^ 2) * q11EdgeS001G002082F00LogH1)) = q11EdgeS001G002082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 0 5 q11EdgeS001G002082F00LogH1 q11EdgeS001G002082F00LogH0 q11EdgeS001G002082F00LogH1_exact hBridge32
theorem q11EdgeS001G002082F00LogP0_exact : (q11EdgeS001G002082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082F00LogP0 := by
  have hBridge1 : q11EdgeS001G002082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082F00LogP1_exact : (q11EdgeS001G002082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082F00LogP1 := by
  have hBridge1 : q11EdgeS001G002082F00LogP1 = N3.frac (3606434058513122781961) (5103428208653111604210441) := rfl
  have hBridge2 : q11EdgeS001G002082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt4 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge8 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge10 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3606434058513122781961 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 1 * 5103428208653111604210441 := rfl
  have hBridge15 : (q11EdgeS001G002082F00LogP0 * (q11EdgeS001G002082F00LogY ^ 2)) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3606434058513122781961 : Int) * 5103428208653111604210441 = (3606434058513122781961 : Int) * 5103428208653111604210441 := rfl
  have hBridge19 : (q11EdgeS001G002082F00LogP0 * (q11EdgeS001G002082F00LogY ^ 2)) = q11EdgeS001G002082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 0 q11EdgeS001G002082F00LogP0 q11EdgeS001G002082F00LogP1 q11EdgeS001G002082F00LogP0_exact hBridge19
theorem q11EdgeS001G002082F00LogP2_exact : (q11EdgeS001G002082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082F00LogP2 := by
  have hBridge1 : q11EdgeS001G002082F00LogP2 = N3.frac (13006366618403434317863011844843395947005521) (26044979480876307632225947102593791734159013414481) := rfl
  have hBridge2 : q11EdgeS001G002082F00LogP1 = N3.frac (3606434058513122781961) (5103428208653111604210441) := rfl
  have hBridge3 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt4 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge8 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge10 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge9.trans hBridge8
  have hInt11 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26044979480876307632225947102593791734159013414481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3606434058513122781961 : Int) * (3606434058513122781961 : Int) * (26044979480876307632225947102593791734159013414481 : Int) = (13006366618403434317863011844843395947005521 : Int) * 5103428208653111604210441 * 5103428208653111604210441 := rfl
  have hBridge15 : (q11EdgeS001G002082F00LogP1 * (q11EdgeS001G002082F00LogY ^ 2)) = N3.frac (13006366618403434317863011844843395947005521) (26044979480876307632225947102593791734159013414481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26044979480876307632225947102593791734159013414481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26044979480876307632225947102593791734159013414481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13006366618403434317863011844843395947005521 : Int) * 26044979480876307632225947102593791734159013414481 = (13006366618403434317863011844843395947005521 : Int) * 26044979480876307632225947102593791734159013414481 := rfl
  have hBridge19 : (q11EdgeS001G002082F00LogP1 * (q11EdgeS001G002082F00LogY ^ 2)) = q11EdgeS001G002082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 1 q11EdgeS001G002082F00LogP1 q11EdgeS001G002082F00LogP2 q11EdgeS001G002082F00LogP1_exact hBridge19
theorem q11EdgeS001G002082F00LogP3_exact : (q11EdgeS001G002082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082F00LogP3 := by
  have hBridge1 : q11EdgeS001G002082F00LogP3 = N3.frac (46906603550118298130547018013119041813988212269140323062946206681) (132918682976495623259570732403108648158811790631068206048565359679480796121) := rfl
  have hBridge2 : q11EdgeS001G002082F00LogP2 = N3.frac (13006366618403434317863011844843395947005521) (26044979480876307632225947102593791734159013414481) := rfl
  have hBridge3 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt4 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge8 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge10 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge9.trans hBridge8
  have hInt11 : (26044979480876307632225947102593791734159013414481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132918682976495623259570732403108648158811790631068206048565359679480796121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13006366618403434317863011844843395947005521 : Int) * (3606434058513122781961 : Int) * (132918682976495623259570732403108648158811790631068206048565359679480796121 : Int) = (46906603550118298130547018013119041813988212269140323062946206681 : Int) * 26044979480876307632225947102593791734159013414481 * 5103428208653111604210441 := rfl
  have hBridge15 : (q11EdgeS001G002082F00LogP2 * (q11EdgeS001G002082F00LogY ^ 2)) = N3.frac (46906603550118298130547018013119041813988212269140323062946206681) (132918682976495623259570732403108648158811790631068206048565359679480796121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132918682976495623259570732403108648158811790631068206048565359679480796121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132918682976495623259570732403108648158811790631068206048565359679480796121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46906603550118298130547018013119041813988212269140323062946206681 : Int) * 132918682976495623259570732403108648158811790631068206048565359679480796121 = (46906603550118298130547018013119041813988212269140323062946206681 : Int) * 132918682976495623259570732403108648158811790631068206048565359679480796121 := rfl
  have hBridge19 : (q11EdgeS001G002082F00LogP2 * (q11EdgeS001G002082F00LogY ^ 2)) = q11EdgeS001G002082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 2 q11EdgeS001G002082F00LogP2 q11EdgeS001G002082F00LogP3 q11EdgeS001G002082F00LogP2_exact hBridge19
theorem q11EdgeS001G002082F00LogP4_exact : (q11EdgeS001G002082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082F00LogP4 := by
  have hBridge1 : q11EdgeS001G002082F00LogP4 = N3.frac (169165572612319187212980915960249074643897611068217438839334352636206787587046804481441) (678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361) := rfl
  have hBridge2 : q11EdgeS001G002082F00LogP3 = N3.frac (46906603550118298130547018013119041813988212269140323062946206681) (132918682976495623259570732403108648158811790631068206048565359679480796121) := rfl
  have hBridge3 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt4 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge8 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge10 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge9.trans hBridge8
  have hInt11 : (132918682976495623259570732403108648158811790631068206048565359679480796121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46906603550118298130547018013119041813988212269140323062946206681 : Int) * (3606434058513122781961 : Int) * (678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361 : Int) = (169165572612319187212980915960249074643897611068217438839334352636206787587046804481441 : Int) * 132918682976495623259570732403108648158811790631068206048565359679480796121 * 5103428208653111604210441 := rfl
  have hBridge15 : (q11EdgeS001G002082F00LogP3 * (q11EdgeS001G002082F00LogY ^ 2)) = N3.frac (169165572612319187212980915960249074643897611068217438839334352636206787587046804481441) (678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169165572612319187212980915960249074643897611068217438839334352636206787587046804481441 : Int) * 678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361 = (169165572612319187212980915960249074643897611068217438839334352636206787587046804481441 : Int) * 678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361 := rfl
  have hBridge19 : (q11EdgeS001G002082F00LogP3 * (q11EdgeS001G002082F00LogY ^ 2)) = q11EdgeS001G002082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 3 q11EdgeS001G002082F00LogP3 q11EdgeS001G002082F00LogP4 q11EdgeS001G002082F00LogP3_exact hBridge19
theorem q11EdgeS001G002082F00LogP5_exact : (q11EdgeS001G002082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082F00LogP5 := by
  have hBridge1 : q11EdgeS001G002082F00LogP5 = N3.frac (610084482596942656362631246505901182767861517293009820383073116563091856622822656343072310081410247914085801) (3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201) := rfl
  have hBridge2 : q11EdgeS001G002082F00LogP4 = N3.frac (169165572612319187212980915960249074643897611068217438839334352636206787587046804481441) (678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361) := rfl
  have hBridge3 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt4 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge8 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge10 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge9.trans hBridge8
  have hInt11 : (678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169165572612319187212980915960249074643897611068217438839334352636206787587046804481441 : Int) * (3606434058513122781961 : Int) * (3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201 : Int) = (610084482596942656362631246505901182767861517293009820383073116563091856622822656343072310081410247914085801 : Int) * 678340956159267898999752273087538966748043744352499406260562314837901782026377152666092906300499361 * 5103428208653111604210441 := rfl
  have hBridge15 : (q11EdgeS001G002082F00LogP4 * (q11EdgeS001G002082F00LogY ^ 2)) = N3.frac (610084482596942656362631246505901182767861517293009820383073116563091856622822656343072310081410247914085801) (3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (610084482596942656362631246505901182767861517293009820383073116563091856622822656343072310081410247914085801 : Int) * 3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201 = (610084482596942656362631246505901182767861517293009820383073116563091856622822656343072310081410247914085801 : Int) * 3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201 := rfl
  have hBridge19 : (q11EdgeS001G002082F00LogP4 * (q11EdgeS001G002082F00LogY ^ 2)) = q11EdgeS001G002082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 4 q11EdgeS001G002082F00LogP4 q11EdgeS001G002082F00LogP5 q11EdgeS001G002082F00LogP4_exact hBridge19
theorem q11EdgeS001G002082F00LogP6_exact : (q11EdgeS001G002082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082F00LogP6 := by
  have hBridge1 : q11EdgeS001G002082F00LogP6 = N3.frac (2200229456607970529520564231599858105965591659498271997374161203291193777792324608375573015141431797326342543460420861527169035761) (17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641) := rfl
  have hBridge2 : q11EdgeS001G002082F00LogP5 = N3.frac (610084482596942656362631246505901182767861517293009820383073116563091856622822656343072310081410247914085801) (3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201) := rfl
  have hBridge3 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hInt4 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge8 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge10 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge9.trans hBridge8
  have hInt11 : (3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (610084482596942656362631246505901182767861517293009820383073116563091856622822656343072310081410247914085801 : Int) * (3606434058513122781961 : Int) * (17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641 : Int) = (2200229456607970529520564231599858105965591659498271997374161203291193777792324608375573015141431797326342543460420861527169035761 : Int) * 3461864370747931486463054621623616314813395948832618466651057417722692724865494587913369384560787012244521188958468430028201 * 5103428208653111604210441 := rfl
  have hBridge15 : (q11EdgeS001G002082F00LogP5 * (q11EdgeS001G002082F00LogY ^ 2)) = N3.frac (2200229456607970529520564231599858105965591659498271997374161203291193777792324608375573015141431797326342543460420861527169035761) (17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2200229456607970529520564231599858105965591659498271997374161203291193777792324608375573015141431797326342543460420861527169035761 : Int) * 17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641 = (2200229456607970529520564231599858105965591659498271997374161203291193777792324608375573015141431797326342543460420861527169035761 : Int) * 17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641 := rfl
  have hBridge19 : (q11EdgeS001G002082F00LogP5 * (q11EdgeS001G002082F00LogY ^ 2)) = q11EdgeS001G002082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00LogY ^ 2) 5 q11EdgeS001G002082F00LogP5 q11EdgeS001G002082F00LogP6 q11EdgeS001G002082F00LogP5_exact hBridge19
def q11EdgeS001G002082F00LogPositive : QI := ⟨((2344841103995 : Rat) / 1099511627776), ((2344841103997 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082F00LogPositive_exact : logPos q11EdgeS001G002082F00LogArgument q11EdgeS001G002082F00LogK = q11EdgeS001G002082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082F00LogArgument q11EdgeS001G002082F00LogK q11EdgeS001G002082F00LogDown q11EdgeS001G002082F00LogUp q11EdgeS001G002082F00LogY q11EdgeS001G002082F00LogH0 q11EdgeS001G002082F00LogP6 q11EdgeS001G002082F00LogPositive
    q11EdgeS001G002082F00LogDown_exact q11EdgeS001G002082F00LogUp_exact q11EdgeS001G002082F00LogY_exact q11EdgeS001G002082F00LogH0_exact q11EdgeS001G002082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F00LogDown = N3.frac (1159565220995) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082F00LogUp = N3.frac (289891305249) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G002082F00LogY = N3.frac (60053593219) (2259076848771) := rfl
  have hBridge7 : q11EdgeS001G002082F00LogH0 = N3.frac (148125763283627902924789587308036098067966568223875786359092875206041306567021773667506110966148818394563853114405657463707788) (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265) := rfl
  have hBridge8 : q11EdgeS001G002082F00LogP6 = N3.frac (2200229456607970529520564231599858105965591659498271997374161203291193777792324608375573015141431797326342543460420861527169035761) (17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1159565220995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159565220994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2259076848771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259076848770 rfl
  have hInt15 : (0 : Int) * 2259076848771 ≤ (60053593219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60053593219 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G002082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60053593219 : Int) * (148125763283627902924789587308036098067966568223875786359092875206041306567021773667506110966148818394563853114405657463707788 : Int) * (334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315 : Int) = (8895484333488875804803334227363685083141656102608047797592712589464735435887198956144297746157776218884642275853783622277758756034289572 : Int) * 2259076848771 * 148090864748661513587586225480565809022573048922284234406739678424804077674801712927405245895100333301571184194334482840095265 := rfl
  have hBridge21 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0) = N3.frac (8895484333488875804803334227363685083141656102608047797592712589464735435887198956144297746157776218884642275853783622277758756034289572) (334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8895484333488875804803334227363685083141656102608047797592712589464735435887198956144297746157776218884642275853783622277758756034289572 : Int) * (334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315 : Int) = (17790968666977751609606668454727370166283312205216095595185425178929470871774397912288595492315552437769284551707567244555517512068579144 : Int) * 1 * 334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0)) = N3.frac (17790968666977751609606668454727370166283312205216095595185425178929470871774397912288595492315552437769284551707567244555517512068579144) (334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39911960742175922762135273355979172088881687505209647844220688940214491406856846020841840916194068711930441526842057382709623593029565162245684413797339894128211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60053593219 : Int) * (2200229456607970529520564231599858105965591659498271997374161203291193777792324608375573015141431797326342543460420861527169035761 : Int) * (39911960742175922762135273355979172088881687505209647844220688940214491406856846020841840916194068711930441526842057382709623593029565162245684413797339894128211 : Int) = (132131684775596473732967995459859184273777438730168384163726513043780915136444137891790142227336872909868226898025943044694136390243558104659 : Int) * 2259076848771 * 17667376284206147398405073518689285600598677954822751182943532949776406854920429132607440211769959367338796636910089379859796908138497175227968646641 := rfl
  have hBridge31 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) = N3.frac (132131684775596473732967995459859184273777438730168384163726513043780915136444137891790142227336872909868226898025943044694136390243558104659) (39911960742175922762135273355979172088881687505209647844220688940214491406856846020841840916194068711930441526842057382709623593029565162245684413797339894128211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2259076848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60053593219 : Int) * (60053593219 : Int) * (5103428208653111604210441 : Int) = (3606434058513122781961 : Int) * 2259076848771 * 2259076848771 := rfl
  have hBridge36 : (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) = N3.frac (3606434058513122781961) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G002082F00LogY ^ 2) = (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogY) := pow_two q11EdgeS001G002082F00LogY
  have hBridge38 : (q11EdgeS001G002082F00LogY ^ 2) = N3.frac (3606434058513122781961) (5103428208653111604210441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5103428208653111604210441 - (3606434058513122781961 : Int) * 1) * (5103428208653111604210441 : Int) = (5099821774594598481428480 : Int) * 1 * 5103428208653111604210441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2)) = N3.frac (5099821774594598481428480) (5103428208653111604210441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39911960742175922762135273355979172088881687505209647844220688940214491406856846020841840916194068711930441526842057382709623593029565162245684413797339894128211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5103428208653111604210441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39883756200311580496536492840930211348106911567360526405436844572038211235186253597274980709377548686062202355901727857328248101794812757698298548078529038254080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5099821774594598481428480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (132131684775596473732967995459859184273777438730168384163726513043780915136444137891790142227336872909868226898025943044694136390243558104659 : Int) * 5103428208653111604210441 * (39883756200311580496536492840930211348106911567360526405436844572038211235186253597274980709377548686062202355901727857328248101794812757698298548078529038254080 : Int) = (132131684775596473732967995459859184273777438730168384163726513043780915136444137891790142227336872909868226898025943044694136390243558104659 : Int) * 39911960742175922762135273355979172088881687505209647844220688940214491406856846020841840916194068711930441526842057382709623593029565162245684413797339894128211 * (5099821774594598481428480 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2))) = N3.frac (132131684775596473732967995459859184273777438730168384163726513043780915136444137891790142227336872909868226898025943044694136390243558104659) (39883756200311580496536492840930211348106911567360526405436844572038211235186253597274980709377548686062202355901727857328248101794812757698298548078529038254080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39883756200311580496536492840930211348106911567360526405436844572038211235186253597274980709377548686062202355901727857328248101794812757698298548078529038254080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19941878100155790248268246420465105674053455783680263202718422286019105617593126798637490354688774343031101177950863928664124050897406378849149274039264519127040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (132131684775596473732967995459859184273777438730168384163726513043780915136444137891790142227336872909868226898025943044694136390243558104659 : Int) * (19941878100155790248268246420465105674053455783680263202718422286019105617593126798637490354688774343031101177950863928664124050897406378849149274039264519127040 : Int) = (132131684775596473732967995459859184273777438730168384163726513043780915136444137891790142227336872909868226898025943044694136390243558104659 : Int) * 1 * 39883756200311580496536492840930211348106911567360526405436844572038211235186253597274980709377548686062202355901727857328248101794812757698298548078529038254080 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2)))) = N3.frac (132131684775596473732967995459859184273777438730168384163726513043780915136444137891790142227336872909868226898025943044694136390243558104659) (19941878100155790248268246420465105674053455783680263202718422286019105617593126798637490354688774343031101177950863928664124050897406378849149274039264519127040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G002082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G002082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G002082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G002082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((289891305249 : Int) * 1099511627776 - (1159565220995 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G002082F00LogUp - q11EdgeS001G002082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159565220995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1159565220995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1159565220995 : Int) = (1 : Int) * 1099511627776 * (1159565220995 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G002082F00LogUp - q11EdgeS001G002082F00LogDown) / q11EdgeS001G002082F00LogDown) = N3.frac (1) (1159565220995) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19941878100155790248268246420465105674053455783680263202718422286019105617593126798637490354688774343031101177950863928664124050897406378849149274039264519127040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((17790968666977751609606668454727370166283312205216095595185425178929470871774397912288595492315552437769284551707567244555517512068579144 : Int) * 19941878100155790248268246420465105674053455783680263202718422286019105617593126798637490354688774343031101177950863928664124050897406378849149274039264519127040 - (132131684775596473732967995459859184273777438730168384163726513043780915136444137891790142227336872909868226898025943044694136390243558104659 : Int) * 334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315) * (307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416 : Int) = (16331538491817007567222381659451908188371267229084453202579887584287858690833922429203618211790166540187960300604776289430387641765887499320701366346177715200053 : Int) * 334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315 * 19941878100155790248268246420465105674053455783680263202718422286019105617593126798637490354688774343031101177950863928664124050897406378849149274039264519127040 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2))))) = N3.frac (16331538491817007567222381659451908188371267229084453202579887584287858690833922429203618211790166540187960300604776289430387641765887499320701366346177715200053) (307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G002082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((16331538491817007567222381659451908188371267229084453202579887584287858690833922429203618211790166540187960300604776289430387641765887499320701366346177715200053 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416) * (146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000 : Int) = (312298904655808660280609638007802581439830221067040833469763385770753975983620430568627806388557144028792586381094276811621138226726526802581522679703797171242669546814339586233 : Int) * 307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2))))) + ((q11EdgeS001G002082F00LogK : Rat) * L2.lo)) = N3.frac (312298904655808660280609638007802581439830221067040833469763385770753975983620430568627806388557144028792586381094276811621138226726526802581522679703797171242669546814339586233) (146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19941878100155790248268246420465105674053455783680263202718422286019105617593126798637490354688774343031101177950863928664124050897406378849149274039264519127040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1535524613711995849116654974375813136902116095343380266609318516023471132554670763495086757311035624413394790702216522507137551919100291171384494101023367972782080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((17790968666977751609606668454727370166283312205216095595185425178929470871774397912288595492315552437769284551707567244555517512068579144 : Int) * 19941878100155790248268246420465105674053455783680263202718422286019105617593126798637490354688774343031101177950863928664124050897406378849149274039264519127040 + (132131684775596473732967995459859184273777438730168384163726513043780915136444137891790142227336872909868226898025943044694136390243558104659 : Int) * 334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315) * (1535524613711995849116654974375813136902116095343380266609318516023471132554670763495086757311035624413394790702216522507137551919100291171384494101023367972782080 : Int) = (81657692459085037856460187752701397896733407446240580391061163485885224615383495154760351989963229936275483406033759875271645151125432725486403835828396524117751 : Int) * 334548644068178621055571489162882872948800522965507485942751767420036292876662166552315616382397644183785221212875945965944385545638169315 * 19941878100155790248268246420465105674053455783680263202718422286019105617593126798637490354688774343031101177950863928664124050897406378849149274039264519127040 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2))))) = N3.frac (81657692459085037856460187752701397896733407446240580391061163485885224615383495154760351989963229936275483406033759875271645151125432725486403835828396524117751) (1535524613711995849116654974375813136902116095343380266609318516023471132554670763495086757311035624413394790702216522507137551919100291171384494101023367972782080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1535524613711995849116654974375813136902116095343380266609318516023471132554670763495086757311035624413394790702216522507137551919100291171384494101023367972782080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159565220995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((81657692459085037856460187752701397896733407446240580391061163485885224615383495154760351989963229936275483406033759875271645151125432725486403835828396524117751 : Int) * 1159565220995 + (1 : Int) * 1535524613711995849116654974375813136902116095343380266609318516023471132554670763495086757311035624413394790702216522507137551919100291171384494101023367972782080) * (307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416 : Int) = (16331538492081852460722990390639720401637142226938588361493250845908041395372886680126497552482897370221211341692511345240606893203833904146189146791460993146827 : Int) * 1535524613711995849116654974375813136902116095343380266609318516023471132554670763495086757311035624413394790702216522507137551919100291171384494101023367972782080 * 1159565220995 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2))))) + ((q11EdgeS001G002082F00LogUp - q11EdgeS001G002082F00LogDown) / q11EdgeS001G002082F00LogDown)) = N3.frac (16331538492081852460722990390639720401637142226938588361493250845908041395372886680126497552482897370221211341692511345240606893203833904146189146791460993146827) (307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G002082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((16331538492081852460722990390639720401637142226938588361493250845908041395372886680126497552482897370221211341692511345240606893203833904146189146791460993146827 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416) * (146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000 : Int) = (312298904655934948167430394681336502549380634190400333897512367684714533379796079906652404519844496251297346691970339410068106365354187705715759164039097355802303133917522388807 : Int) * 307104922742399169823330994875162627380423219068676053321863703204694226510934152699017351462207124882678958140443304501427510383820058234276898820204673594556416 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2))))) + ((q11EdgeS001G002082F00LogUp - q11EdgeS001G002082F00LogDown) / q11EdgeS001G002082F00LogDown)) + ((q11EdgeS001G002082F00LogK : Rat) * L2.hi)) = N3.frac (312298904655934948167430394681336502549380634190400333897512367684714533379796079906652404519844496251297346691970339410068106365354187705715759164039097355802303133917522388807) (146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344841103995 : Int) * 146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000 ≤ (312298904655808660280609638007802581439830221067040833469763385770753975983620430568627806388557144028792586381094276811621138226726526802581522679703797171242669546814339586233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49536384277212761937689775698668483120777000607660159958130375259693112554313567118181748773260423673280306926531377466367626907423486306131571936191801165498753717480150007808 rfl
  have hInt114 : (312298904655808660280609638007802581439830221067040833469763385770753975983620430568627806388557144028792586381094276811621138226726526802581522679703797171242669546814339586233 : Int) * 1099511627776 < ((2344841103995 : Int)+1) * 146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96902654353463111734476569361280737241134400696907202503848395570792339387622044939989214257653465678888233141352736084499220313865222492408972011125643442501246282519849992191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2))))) + ((q11EdgeS001G002082F00LogK : Rat) * L2.lo))) = N3.frac (2344841103995) 1099511627776 := root129_rdn_cert (2344841103995 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344841103997 : Int)-1) * 146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000 < (312298904655934948167430394681336502549380634190400333897512367684714533379796079906652404519844496251297346691970339410068106365354187705715759164039097355802303133917522388807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41952345653218315926820048152462015557142204251544181241708046158571981477580698720015182309606883641171151070745451630009042070613394634024459291630303655441157446108532703231 rfl
  have hInt118 : (312298904655934948167430394681336502549380634190400333897512367684714533379796079906652404519844496251297346691970339410068106365354187705715759164039097355802303133917522388807 : Int) * 1099511627776 ≤ (2344841103997 : Int) * 146439038630675873672166345059949220361911401304567362461978770830485451941935612058170963030913889352168540067884113550866847221288708798540543947317444608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104486692977457557745346296907487204804769197053023181220270724671913470464354913338155780721307005710997388997138661920857805150675314164516084655687140952558842553891467296768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2))))) + ((q11EdgeS001G002082F00LogUp - q11EdgeS001G002082F00LogDown) / q11EdgeS001G002082F00LogDown)) + ((q11EdgeS001G002082F00LogK : Rat) * L2.hi))) = N3.frac (2344841103997) 1099511627776 := root129_rup_cert (2344841103997 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G002082F00LogPositive.lo = N3.frac (2344841103995) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G002082F00LogPositive.hi = N3.frac (2344841103997) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344841103995 : Int) * 1099511627776 = (2344841103995 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2))))) + ((q11EdgeS001G002082F00LogK : Rat) * L2.lo))) = q11EdgeS001G002082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344841103997 : Int) * 1099511627776 = (2344841103997 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082F00LogY * q11EdgeS001G002082F00LogP6) / ((1 : Rat) - (q11EdgeS001G002082F00LogY ^ 2))))) + ((q11EdgeS001G002082F00LogUp - q11EdgeS001G002082F00LogDown) / q11EdgeS001G002082F00LogDown)) + ((q11EdgeS001G002082F00LogK : Rat) * L2.hi))) = q11EdgeS001G002082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G002082F00LogValue : QI := ⟨((2344841103995 : Rat) / 1099511627776), ((2344841103997 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082F00LogValue_exact : logI q11EdgeS001G002082F00LogArgument = q11EdgeS001G002082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082F00LogArgument q11EdgeS001G002082F00LogK q11EdgeS001G002082F00LogPositive q11EdgeS001G002082F00LogValue q11EdgeS001G002082F00LogK_exact q11EdgeS001G002082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F00LogArgument = N3.frac (13210780230580089107210244759153747109402681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (13210780230580089107210244759153747109402681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13210780230580089107210244759153747109402680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082F00LogPositive.lo = N3.frac (2344841103995) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G002082F00LogPositive.hi = N3.frac (2344841103997) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G002082F00LogValue.lo = N3.frac (2344841103995) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G002082F00LogValue.hi = N3.frac (2344841103997) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2344841103995 : Int) * 1099511627776 = (2344841103995 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G002082F00LogPositive.lo = q11EdgeS001G002082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2344841103997 : Int) * 1099511627776 = (2344841103997 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G002082F00LogPositive.hi = q11EdgeS001G002082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082F00AtanMagnitude : Rat := ((3633464938214841050709 : Rat) / 93342237725000000000)
def q11EdgeS001G002082F00AtanReduced : Rat := ((93342237725000000000 : Rat) / 3633464938214841050709)
def q11EdgeS001G002082F00AtanRatio : Rat := ((93342237725000000000 : Rat) / 3633464938214841050709)
def q11EdgeS001G002082F00AtanDown : Rat := ((28246006907 : Rat) / 1099511627776)
def q11EdgeS001G002082F00AtanUp : Rat := ((7061501727 : Rat) / 274877906944)
def q11EdgeS001G002082F00AtanIndex : Nat := 0
theorem q11EdgeS001G002082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082F00AtanArgument = q11EdgeS001G002082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082F00AtanArgument = N3.frac (3633464938214841050709) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (3633464938214841050709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633464938214841050709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082F00AtanMagnitude = N3.frac (3633464938214841050709) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633464938214841050709 : Int) * 93342237725000000000 = (3633464938214841050709 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082F00AtanArgument = q11EdgeS001G002082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082F00AtanMagnitude = q11EdgeS001G002082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G002082F00AtanMagnitude = N3.frac (3633464938214841050709) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (3633464938214841050709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3540122700489841050708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (3633464938214841050709 : Int) = (93342237725000000000 : Int) * 1 * (3633464938214841050709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082F00AtanMagnitude) = N3.frac (93342237725000000000) (3633464938214841050709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082F00AtanReduced = N3.frac (93342237725000000000) (3633464938214841050709) := rfl
  have hInt14 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 3633464938214841050709 = (93342237725000000000 : Int) * 3633464938214841050709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082F00AtanMagnitude) = q11EdgeS001G002082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082F00AtanIndex_exact : atIdx q11EdgeS001G002082F00AtanReduced = q11EdgeS001G002082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G002082F00AtanReduced = N3.frac (93342237725000000000) (3633464938214841050709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3633464938214841050709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633464938214841050708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 3633464938214841050709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2886727036414841050708 rfl
  have hBridge13 : q11EdgeS001G002082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082F00AtanIndex]
theorem q11EdgeS001G002082F00AtanRatio_exact : (q11EdgeS001G002082F00AtanReduced - (q11EdgeS001G002082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082F00AtanReduced * ((q11EdgeS001G002082F00AtanIndex : Rat) / 4)) = q11EdgeS001G002082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G002082F00AtanReduced = N3.frac (93342237725000000000) (3633464938214841050709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 3633464938214841050709) * (3633464938214841050709 : Int) = (93342237725000000000 : Int) * 3633464938214841050709 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082F00AtanReduced - ((q11EdgeS001G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (3633464938214841050709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3633464938214841050709 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082F00AtanReduced * ((q11EdgeS001G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082F00AtanReduced * ((q11EdgeS001G002082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (3633464938214841050709 : Int) = (93342237725000000000 : Int) * 3633464938214841050709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082F00AtanReduced - ((q11EdgeS001G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082F00AtanReduced * ((q11EdgeS001G002082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (3633464938214841050709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082F00AtanRatio = N3.frac (93342237725000000000) (3633464938214841050709) := rfl
  have hInt35 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3633464938214841050709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 3633464938214841050709 = (93342237725000000000 : Int) * 3633464938214841050709 := rfl
  have hBridge38 : ((q11EdgeS001G002082F00AtanReduced - ((q11EdgeS001G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082F00AtanReduced * ((q11EdgeS001G002082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082F00AtanDown_exact : rdn q11EdgeS001G002082F00AtanRatio = q11EdgeS001G002082F00AtanDown := by
  have hBridge1 : q11EdgeS001G002082F00AtanRatio = N3.frac (93342237725000000000) (3633464938214841050709) := rfl
  have hInt2 : 0 < (3633464938214841050709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28246006907 : Int) * 3633464938214841050709 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110376481366448752937 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((28246006907 : Int)+1) * 3633464938214841050709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3523088456848392297771 rfl
  have hBridge5 : (rdn q11EdgeS001G002082F00AtanRatio) = N3.frac (28246006907) 1099511627776 := root129_rdn_cert (28246006907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28246006907 : Int) * 1099511627776 = (28246006907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082F00AtanRatio) = q11EdgeS001G002082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082F00AtanUp_exact : rup q11EdgeS001G002082F00AtanRatio = q11EdgeS001G002082F00AtanUp := by
  have hBridge1 : q11EdgeS001G002082F00AtanRatio = N3.frac (93342237725000000000) (3633464938214841050709) := rfl
  have hInt2 : 0 < (3633464938214841050709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28246006908 : Int)-1) * 3633464938214841050709 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110376481366448752936 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (28246006908 : Int) * 3633464938214841050709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3523088456848392297772 rfl
  have hBridge5 : (rup q11EdgeS001G002082F00AtanRatio) = N3.frac (28246006908) 1099511627776 := root129_rup_cert (28246006908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082F00AtanUp = N3.frac (7061501727) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28246006908 : Int) * 274877906944 = (7061501727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082F00AtanRatio) = q11EdgeS001G002082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082F00AtanH0 : Rat := ((8945528291075881593532440145169645141622394075748885956428582096669387128405732683067113863502392430088414842919868924043933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G002082F00AtanH1 : Rat := ((2466088595289164798017723674615770306122903160726449414025203459725464140877231387734408325963182043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G002082F00AtanH2 : Rat := ((1223848122229456004468385512606553442717019205436564775143359260733139903213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G002082F00AtanH3 : Rat := ((144614433724062721120224144805268460044158419289039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G002082F00AtanH4 : Rat := ((13291003483605208296408095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G002082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082F00AtanP1 : Rat := ((797836906190291706649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G002082F00AtanP2 : Rat := ((636543728879296328976806509607389070809201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G002082F00AtanP3 : Rat := ((507858079303889623093173097949015633643670723397339165742077449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G002082F00AtanP4 : Rat := ((405187918775559111300383716472398850041388382953751132920556351117082586320946258401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G002082F00AtanP5 : Rat := ((323273875541575290357365314641651692011081390477564764661043105693772730205427408763822072873737243808249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G002082F00AtanP6 : Rat := ((257919828714235841516614758101442643514102862625805331065804546392128555121294250218052101332238492872261347452659110314347601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G002082F00AtanH6_exact : hsum (-q11EdgeS001G002082F00AtanDown ^ 2) 6 0 = q11EdgeS001G002082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge8 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (-797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082F00AtanH5_exact : hsum (-q11EdgeS001G002082F00AtanDown ^ 2) 5 1 = q11EdgeS001G002082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge8 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (-797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-797836906190291706649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH6)) = q11EdgeS001G002082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F00AtanDown ^ 2) 5 0 q11EdgeS001G002082F00AtanH6 q11EdgeS001G002082F00AtanH5 q11EdgeS001G002082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3c1ce04c0b6f8796 : q11EdgeS001G002082F00AtanH4 = N3.frac (13291003483605208296408095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanH4_exact : hsum (-q11EdgeS001G002082F00AtanDown ^ 2) 4 2 = q11EdgeS001G002082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge8 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (-797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F00AtanH4 = N3.frac (13291003483605208296408095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c1ce04c0b6f8796
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-797836906190291706649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-797836906190291706649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH5) = N3.frac (-797836906190291706649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-797836906190291706649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291003483605208296408095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH5)) = N3.frac (13291003483605208296408095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291003483605208296408095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291003483605208296408095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH5)) = q11EdgeS001G002082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F00AtanDown ^ 2) 4 1 q11EdgeS001G002082F00AtanH5 q11EdgeS001G002082F00AtanH4 q11EdgeS001G002082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_45c705aafc9f21a6 : q11EdgeS001G002082F00AtanH3 = N3.frac (144614433724062721120224144805268460044158419289039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanH3_exact : hsum (-q11EdgeS001G002082F00AtanDown ^ 2) 3 3 = q11EdgeS001G002082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge8 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (-797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F00AtanH3 = N3.frac (144614433724062721120224144805268460044158419289039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_45c705aafc9f21a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F00AtanH4 = N3.frac (13291003483605208296408095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c1ce04c0b6f8796
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-797836906190291706649 : Int) * (13291003483605208296408095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-10604053099523968848664804806222700254128923655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH4) = N3.frac (-10604053099523968848664804806222700254128923655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-10604053099523968848664804806222700254128923655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144614433724062721120224144805268460044158419289039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH4)) = N3.frac (144614433724062721120224144805268460044158419289039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144614433724062721120224144805268460044158419289039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144614433724062721120224144805268460044158419289039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH4)) = q11EdgeS001G002082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F00AtanDown ^ 2) 3 2 q11EdgeS001G002082F00AtanH4 q11EdgeS001G002082F00AtanH3 q11EdgeS001G002082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a97834ad3b7198c : q11EdgeS001G002082F00AtanH2 = N3.frac (1223848122229456004468385512606553442717019205436564775143359260733139903213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanH2_exact : hsum (-q11EdgeS001G002082F00AtanDown ^ 2) 2 4 = q11EdgeS001G002082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge8 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (-797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F00AtanH2 = N3.frac (1223848122229456004468385512606553442717019205436564775143359260733139903213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a97834ad3b7198c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F00AtanH3 = N3.frac (144614433724062721120224144805268460044158419289039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_45c705aafc9f21a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-797836906190291706649 : Int) * (144614433724062721120224144805268460044158419289039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-115378732392867186567931081657817750285427019647832566982767352529120311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH3) = N3.frac (-115378732392867186567931081657817750285427019647832566982767352529120311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-115378732392867186567931081657817750285427019647832566982767352529120311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223848122229456004468385512606553442717019205436564775143359260733139903213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH3)) = N3.frac (1223848122229456004468385512606553442717019205436564775143359260733139903213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223848122229456004468385512606553442717019205436564775143359260733139903213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223848122229456004468385512606553442717019205436564775143359260733139903213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH3)) = q11EdgeS001G002082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F00AtanDown ^ 2) 2 3 q11EdgeS001G002082F00AtanH3 q11EdgeS001G002082F00AtanH2 q11EdgeS001G002082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e832016429ea22d3 : q11EdgeS001G002082F00AtanH1 = N3.frac (2466088595289164798017723674615770306122903160726449414025203459725464140877231387734408325963182043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanH1_exact : hsum (-q11EdgeS001G002082F00AtanDown ^ 2) 1 5 = q11EdgeS001G002082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge8 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (-797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F00AtanH1 = N3.frac (2466088595289164798017723674615770306122903160726449414025203459725464140877231387734408325963182043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e832016429ea22d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F00AtanH2 = N3.frac (1223848122229456004468385512606553442717019205436564775143359260733139903213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a97834ad3b7198c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-797836906190291706649 : Int) * (1223848122229456004468385512606553442717019205436564775143359260733139903213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-976431199486347148526396010062386243220562595484535263629597309199642399408447542112884448563237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH2) = N3.frac (-976431199486347148526396010062386243220562595484535263629597309199642399408447542112884448563237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-976431199486347148526396010062386243220562595484535263629597309199642399408447542112884448563237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466088595289164798017723674615770306122903160726449414025203459725464140877231387734408325963182043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH2)) = N3.frac (2466088595289164798017723674615770306122903160726449414025203459725464140877231387734408325963182043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466088595289164798017723674615770306122903160726449414025203459725464140877231387734408325963182043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466088595289164798017723674615770306122903160726449414025203459725464140877231387734408325963182043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH2)) = q11EdgeS001G002082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F00AtanDown ^ 2) 1 4 q11EdgeS001G002082F00AtanH2 q11EdgeS001G002082F00AtanH1 q11EdgeS001G002082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_593715294487e02a : q11EdgeS001G002082F00AtanH0 = N3.frac (8945528291075881593532440145169645141622394075748885956428582096669387128405732683067113863502392430088414842919868924043933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanH0_exact : hsum (-q11EdgeS001G002082F00AtanDown ^ 2) 0 6 = q11EdgeS001G002082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge8 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (-797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F00AtanH0 = N3.frac (8945528291075881593532440145169645141622394075748885956428582096669387128405732683067113863502392430088414842919868924043933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_593715294487e02a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F00AtanH1 = N3.frac (2466088595289164798017723674615770306122903160726449414025203459725464140877231387734408325963182043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e832016429ea22d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-797836906190291706649 : Int) * (2466088595289164798017723674615770306122903160726449414025203459725464140877231387734408325963182043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1967536495256669625319785820791002930036496404373515529652573743956881882622056324607285613285155836989647965701140503907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH1) = N3.frac (-1967536495256669625319785820791002930036496404373515529652573743956881882622056324607285613285155836989647965701140503907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1967536495256669625319785820791002930036496404373515529652573743956881882622056324607285613285155836989647965701140503907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945528291075881593532440145169645141622394075748885956428582096669387128405732683067113863502392430088414842919868924043933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH1)) = N3.frac (8945528291075881593532440145169645141622394075748885956428582096669387128405732683067113863502392430088414842919868924043933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945528291075881593532440145169645141622394075748885956428582096669387128405732683067113863502392430088414842919868924043933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945528291075881593532440145169645141622394075748885956428582096669387128405732683067113863502392430088414842919868924043933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082F00AtanDown ^ 2)) * q11EdgeS001G002082F00AtanH1)) = q11EdgeS001G002082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F00AtanDown ^ 2) 0 5 q11EdgeS001G002082F00AtanH1 q11EdgeS001G002082F00AtanH0 q11EdgeS001G002082F00AtanH1_exact hBridge33
theorem q11EdgeS001G002082F00AtanP0_exact : (q11EdgeS001G002082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G002082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_763d4f43986c4cc0 : q11EdgeS001G002082F00AtanP1 = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanP1_exact : (q11EdgeS001G002082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G002082F00AtanP1 = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_763d4f43986c4cc0
  have hBridge2 : q11EdgeS001G002082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge10 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (797836906190291706649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F00AtanP0 * (q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (797836906190291706649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (797836906190291706649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F00AtanP0 * (q11EdgeS001G002082F00AtanDown ^ 2)) = q11EdgeS001G002082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00AtanDown ^ 2) 0 q11EdgeS001G002082F00AtanP0 q11EdgeS001G002082F00AtanP1 q11EdgeS001G002082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_95c37415853ca6b3 : q11EdgeS001G002082F00AtanP2 = N3.frac (636543728879296328976806509607389070809201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanP2_exact : (q11EdgeS001G002082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G002082F00AtanP2 = N3.frac (636543728879296328976806509607389070809201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95c37415853ca6b3
  have hBridge2 : q11EdgeS001G002082F00AtanP1 = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_763d4f43986c4cc0
  have hBridge3 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge10 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (797836906190291706649 : Int) * (797836906190291706649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (636543728879296328976806509607389070809201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F00AtanP1 * (q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (636543728879296328976806509607389070809201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (636543728879296328976806509607389070809201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (636543728879296328976806509607389070809201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F00AtanP1 * (q11EdgeS001G002082F00AtanDown ^ 2)) = q11EdgeS001G002082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00AtanDown ^ 2) 1 q11EdgeS001G002082F00AtanP1 q11EdgeS001G002082F00AtanP2 q11EdgeS001G002082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_710727411fe0d239 : q11EdgeS001G002082F00AtanP3 = N3.frac (507858079303889623093173097949015633643670723397339165742077449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanP3_exact : (q11EdgeS001G002082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G002082F00AtanP3 = N3.frac (507858079303889623093173097949015633643670723397339165742077449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_710727411fe0d239
  have hBridge2 : q11EdgeS001G002082F00AtanP2 = N3.frac (636543728879296328976806509607389070809201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95c37415853ca6b3
  have hBridge3 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge10 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (636543728879296328976806509607389070809201 : Int) * (797836906190291706649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (507858079303889623093173097949015633643670723397339165742077449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F00AtanP2 * (q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (507858079303889623093173097949015633643670723397339165742077449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (507858079303889623093173097949015633643670723397339165742077449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (507858079303889623093173097949015633643670723397339165742077449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F00AtanP2 * (q11EdgeS001G002082F00AtanDown ^ 2)) = q11EdgeS001G002082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00AtanDown ^ 2) 2 q11EdgeS001G002082F00AtanP2 q11EdgeS001G002082F00AtanP3 q11EdgeS001G002082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_99941bb602b04bb9 : q11EdgeS001G002082F00AtanP4 = N3.frac (405187918775559111300383716472398850041388382953751132920556351117082586320946258401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanP4_exact : (q11EdgeS001G002082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G002082F00AtanP4 = N3.frac (405187918775559111300383716472398850041388382953751132920556351117082586320946258401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99941bb602b04bb9
  have hBridge2 : q11EdgeS001G002082F00AtanP3 = N3.frac (507858079303889623093173097949015633643670723397339165742077449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_710727411fe0d239
  have hBridge3 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge10 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (507858079303889623093173097949015633643670723397339165742077449 : Int) * (797836906190291706649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (405187918775559111300383716472398850041388382953751132920556351117082586320946258401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F00AtanP3 * (q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (405187918775559111300383716472398850041388382953751132920556351117082586320946258401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (405187918775559111300383716472398850041388382953751132920556351117082586320946258401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (405187918775559111300383716472398850041388382953751132920556351117082586320946258401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F00AtanP3 * (q11EdgeS001G002082F00AtanDown ^ 2)) = q11EdgeS001G002082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00AtanDown ^ 2) 3 q11EdgeS001G002082F00AtanP3 q11EdgeS001G002082F00AtanP4 q11EdgeS001G002082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d488782083a1b1f8 : q11EdgeS001G002082F00AtanP5 = N3.frac (323273875541575290357365314641651692011081390477564764661043105693772730205427408763822072873737243808249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanP5_exact : (q11EdgeS001G002082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G002082F00AtanP5 = N3.frac (323273875541575290357365314641651692011081390477564764661043105693772730205427408763822072873737243808249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d488782083a1b1f8
  have hBridge2 : q11EdgeS001G002082F00AtanP4 = N3.frac (405187918775559111300383716472398850041388382953751132920556351117082586320946258401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99941bb602b04bb9
  have hBridge3 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge10 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (405187918775559111300383716472398850041388382953751132920556351117082586320946258401 : Int) * (797836906190291706649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (323273875541575290357365314641651692011081390477564764661043105693772730205427408763822072873737243808249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F00AtanP4 * (q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (323273875541575290357365314641651692011081390477564764661043105693772730205427408763822072873737243808249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323273875541575290357365314641651692011081390477564764661043105693772730205427408763822072873737243808249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (323273875541575290357365314641651692011081390477564764661043105693772730205427408763822072873737243808249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F00AtanP4 * (q11EdgeS001G002082F00AtanDown ^ 2)) = q11EdgeS001G002082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00AtanDown ^ 2) 4 q11EdgeS001G002082F00AtanP4 q11EdgeS001G002082F00AtanP5 q11EdgeS001G002082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_174284e5a29b85ce : q11EdgeS001G002082F00AtanP6 = N3.frac (257919828714235841516614758101442643514102862625805331065804546392128555121294250218052101332238492872261347452659110314347601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanP6_exact : (q11EdgeS001G002082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G002082F00AtanP6 = N3.frac (257919828714235841516614758101442643514102862625805331065804546392128555121294250218052101332238492872261347452659110314347601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_174284e5a29b85ce
  have hBridge2 : q11EdgeS001G002082F00AtanP5 = N3.frac (323273875541575290357365314641651692011081390477564764661043105693772730205427408763822072873737243808249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d488782083a1b1f8
  have hBridge3 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28246006907 : Int) * (28246006907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (797836906190291706649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F00AtanDown ^ 2) = (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanDown) := pow_two q11EdgeS001G002082F00AtanDown
  have hBridge10 : (q11EdgeS001G002082F00AtanDown ^ 2) = N3.frac (797836906190291706649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323273875541575290357365314641651692011081390477564764661043105693772730205427408763822072873737243808249 : Int) * (797836906190291706649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (257919828714235841516614758101442643514102862625805331065804546392128555121294250218052101332238492872261347452659110314347601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F00AtanP5 * (q11EdgeS001G002082F00AtanDown ^ 2)) = N3.frac (257919828714235841516614758101442643514102862625805331065804546392128555121294250218052101332238492872261347452659110314347601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (257919828714235841516614758101442643514102862625805331065804546392128555121294250218052101332238492872261347452659110314347601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (257919828714235841516614758101442643514102862625805331065804546392128555121294250218052101332238492872261347452659110314347601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F00AtanP5 * (q11EdgeS001G002082F00AtanDown ^ 2)) = q11EdgeS001G002082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F00AtanDown ^ 2) 5 q11EdgeS001G002082F00AtanP5 q11EdgeS001G002082F00AtanP6 q11EdgeS001G002082F00AtanP5_exact hBridge19
def q11EdgeS001G002082F00AtanSeries : QI := ⟨((3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773 : Rat) / (45045 * 2 ^ 520)), ((3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G002082F00AtanShifted : QI := ⟨((3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773 : Rat) / (45045 * 2 ^ 520)), ((3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G002082F00AtanPositive : QI := ⟨((4556532704923690907681083767686286735189752036685408333757048213465795333016014898150803671323474360723145939317149604312361568254546021766523256493587001482902248991595218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4556532704926373005388308277288620037724423055602878464200727417787096276477588943235046940199178489433896623115622470804038505562221901421643835527038481407500437253789530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G002082F00AtanValue : QI := ⟨((1698869030511 : Rat) / 1099511627776), ((1698869030513 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f693144714de2585 : q11EdgeS001G002082F00AtanSeries.lo = N3.frac (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7de9e7bbc0a2f803 : q11EdgeS001G002082F00AtanSeries.hi = N3.frac (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanSeries_exact : atser q11EdgeS001G002082F00AtanRatio = q11EdgeS001G002082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082F00AtanRatio q11EdgeS001G002082F00AtanDown q11EdgeS001G002082F00AtanUp q11EdgeS001G002082F00AtanH0 q11EdgeS001G002082F00AtanP6 q11EdgeS001G002082F00AtanSeries
    q11EdgeS001G002082F00AtanDown_exact q11EdgeS001G002082F00AtanUp_exact q11EdgeS001G002082F00AtanH0_exact q11EdgeS001G002082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F00AtanDown = N3.frac (28246006907) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082F00AtanUp = N3.frac (7061501727) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G002082F00AtanH0 = N3.frac (8945528291075881593532440145169645141622394075748885956428582096669387128405732683067113863502392430088414842919868924043933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_593715294487e02a
  have hBridge7 : q11EdgeS001G002082F00AtanP6 = N3.frac (257919828714235841516614758101442643514102862625805331065804546392128555121294250218052101332238492872261347452659110314347601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_174284e5a29b85ce
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28246006907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28246006907 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28246006907 : Int) * (8945528291075881593532440145169645141622394075748885956428582096669387128405732683067113863502392430088414842919868924043933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (252675453896493257952031470869025879357005136249478913922837030954740050524405221264309340133044031791301880273795937676079589889445231 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanH0) = N3.frac (252675453896493257952031470869025879357005136249478913922837030954740050524405221264309340133044031791301880273795937676079589889445231) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28246006907 : Int) * (257919828714235841516614758101442643514102862625805331065804546392128555121294250218052101332238492872261347452659110314347601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7285205263314562508705257812591483115363688209636969537722136888904065098388007614438485910316272371441164288856936085455537279044880107 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanP6) = N3.frac (7285205263314562508705257812591483115363688209636969537722136888904065098388007614438485910316272371441164288856936085455537279044880107) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7285205263314562508705257812591483115363688209636969537722136888904065098388007614438485910316272371441164288856936085455537279044880107 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7285205263314562508705257812591483115363688209636969537722136888904065098388007614438485910316272371441164288856936085455537279044880107 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanP6) / (13 : Rat)) = N3.frac (7285205263314562508705257812591483115363688209636969537722136888904065098388007614438485910316272371441164288856936085455537279044880107) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((252675453896493257952031470869025879357005136249478913922837030954740050524405221264309340133044031791301880273795937676079589889445231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7285205263314562508705257812591483115363688209636969537722136888904065098388007614438485910316272371441164288856936085455537279044880107 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanH0) - ((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanP6) / (13 : Rat))) = N3.frac (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((252675453896493257952031470869025879357005136249478913922837030954740050524405221264309340133044031791301880273795937676079589889445231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7285205263314562508705257812591483115363688209636969537722136888904065098388007614438485910316272371441164288856936085455537279044880107 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3971056442578115264354367009992506494599864665800456171419519410084720969787410438713224036711079042830767575863380484558699147266772496678824397199885412377283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanH0) + ((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanP6) / (13 : Rat))) = N3.frac (3971056442578115264354367009992506494599864665800456171419519410084720969787410438713224036711079042830767575863380484558699147266772496678824397199885412377283) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7061501727 : Int) * 1099511627776 - (28246006907 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G002082F00AtanUp - q11EdgeS001G002082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3971056442578115264354367009992506494599864665800456171419519410084720969787410438713224036711079042830767575863380484558699147266772496678824397199885412377283 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanH0) + ((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G002082F00AtanUp - q11EdgeS001G002082F00AtanDown)) = N3.frac (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082F00AtanSeries.lo = N3.frac (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f693144714de2585
  have hBridge52 : q11EdgeS001G002082F00AtanSeries.hi = N3.frac (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7de9e7bbc0a2f803
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanH0) - ((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanP6) / (13 : Rat))) = q11EdgeS001G002082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanH0) + ((q11EdgeS001G002082F00AtanDown * q11EdgeS001G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G002082F00AtanUp - q11EdgeS001G002082F00AtanDown)) = q11EdgeS001G002082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bfcc89441081abed : q11EdgeS001G002082F00AtanShifted.lo = N3.frac (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84afc8db87686c42 : q11EdgeS001G002082F00AtanShifted.hi = N3.frac (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanShifted_exact : atanS q11EdgeS001G002082F00AtanReduced = q11EdgeS001G002082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082F00AtanReduced q11EdgeS001G002082F00AtanRatio q11EdgeS001G002082F00AtanIndex q11EdgeS001G002082F00AtanSeries q11EdgeS001G002082F00AtanShifted
    q11EdgeS001G002082F00AtanIndex_exact q11EdgeS001G002082F00AtanRatio_exact q11EdgeS001G002082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F00AtanSeries.lo = N3.frac (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f693144714de2585
  have hBridge5 : q11EdgeS001G002082F00AtanSeries.hi = N3.frac (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7de9e7bbc0a2f803
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082F00AtanSeries.lo) = N3.frac (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082F00AtanSeries.hi) = N3.frac (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082F00AtanShifted.lo = N3.frac (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfcc89441081abed
  have hBridge17 : q11EdgeS001G002082F00AtanShifted.hi = N3.frac (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84afc8db87686c42
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082F00AtanSeries.lo) = q11EdgeS001G002082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082F00AtanSeries.hi) = q11EdgeS001G002082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dd6013c559fbee6d : q11EdgeS001G002082F00AtanPositive.lo = N3.frac (4556532704923690907681083767686286735189752036685408333757048213465795333016014898150803671323474360723145939317149604312361568254546021766523256493587001482902248991595218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7b81151431e2241 : q11EdgeS001G002082F00AtanPositive.hi = N3.frac (4556532704926373005388308277288620037724423055602878464200727417787096276477588943235046940199178489433896623115622470804038505562221901421643835527038481407500437253789530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F00AtanPositive_exact : atanP q11EdgeS001G002082F00AtanMagnitude = q11EdgeS001G002082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082F00AtanMagnitude q11EdgeS001G002082F00AtanReduced q11EdgeS001G002082F00AtanShifted q11EdgeS001G002082F00AtanPositive
    q11EdgeS001G002082F00AtanReduced_exact q11EdgeS001G002082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F00AtanMagnitude = N3.frac (3633464938214841050709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (3633464938214841050709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3540122700489841050708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082F00AtanShifted.lo = N3.frac (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfcc89441081abed
  have hBridge24 : q11EdgeS001G002082F00AtanShifted.hi = N3.frac (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84afc8db87686c42
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3971056442718734427803350880055090541815897842042901774755863035575171695033735308688360379069398231243262571704274888671062908595097950743297938011507253355203 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4556532704923690907681083767686286735189752036685408333757048213465795333016014898150803671323474360723145939317149604312361568254546021766523256493587001482902248991595218057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082F00AtanShifted.hi) = N3.frac (4556532704923690907681083767686286735189752036685408333757048213465795333016014898150803671323474360723145939317149604312361568254546021766523256493587001482902248991595218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3971056442578115264303880537517736576414537229159197193430049050791936770890996030073118865579250150062708868504888717024611878744993929606617523856104393235773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4556532704926373005388308277288620037724423055602878464200727417787096276477588943235046940199178489433896623115622470804038505562221901421643835527038481407500437253789530999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082F00AtanShifted.lo) = N3.frac (4556532704926373005388308277288620037724423055602878464200727417787096276477588943235046940199178489433896623115622470804038505562221901421643835527038481407500437253789530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082F00AtanPositive.lo = N3.frac (4556532704923690907681083767686286735189752036685408333757048213465795333016014898150803671323474360723145939317149604312361568254546021766523256493587001482902248991595218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd6013c559fbee6d
  have hBridge46 : q11EdgeS001G002082F00AtanPositive.hi = N3.frac (4556532704926373005388308277288620037724423055602878464200727417787096276477588943235046940199178489433896623115622470804038505562221901421643835527038481407500437253789530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7b81151431e2241
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4556532704923690907681083767686286735189752036685408333757048213465795333016014898150803671323474360723145939317149604312361568254546021766523256493587001482902248991595218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4556532704923690907681083767686286735189752036685408333757048213465795333016014898150803671323474360723145939317149604312361568254546021766523256493587001482902248991595218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082F00AtanShifted.hi) = q11EdgeS001G002082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4556532704926373005388308277288620037724423055602878464200727417787096276477588943235046940199178489433896623115622470804038505562221901421643835527038481407500437253789530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4556532704926373005388308277288620037724423055602878464200727417787096276477588943235046940199178489433896623115622470804038505562221901421643835527038481407500437253789530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082F00AtanShifted.lo) = q11EdgeS001G002082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082F00AtanValue_exact : atanI q11EdgeS001G002082F00AtanArgument = q11EdgeS001G002082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082F00AtanArgument q11EdgeS001G002082F00AtanMagnitude q11EdgeS001G002082F00AtanPositive q11EdgeS001G002082F00AtanValue
    q11EdgeS001G002082F00AtanMagnitude_exact q11EdgeS001G002082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F00AtanArgument = N3.frac (3633464938214841050709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (3633464938214841050709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633464938214841050709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082F00AtanPositive.lo = N3.frac (4556532704923690907681083767686286735189752036685408333757048213465795333016014898150803671323474360723145939317149604312361568254546021766523256493587001482902248991595218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd6013c559fbee6d
  have hBridge10 : q11EdgeS001G002082F00AtanPositive.hi = N3.frac (4556532704926373005388308277288620037724423055602878464200727417787096276477588943235046940199178489433896623115622470804038505562221901421643835527038481407500437253789530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7b81151431e2241
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1698869030511 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4556532704923690907681083767686286735189752036685408333757048213465795333016014898150803671323474360723145939317149604312361568254546021766523256493587001482902248991595218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1261049360281448216817498245319340658332781465874231701321324119395533321111916338436192508259499807069929905067853980272714312398781994007509095513649199040112748749737951232 rfl
  have hInt13 : (4556532704923690907681083767686286735189752036685408333757048213465795333016014898150803671323474360723145939317149604312361568254546021766523256493587001482902248991595218057 : Int) * 1099511627776 < ((1698869030511 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1687948238372185993877384352552643417899191353405965367524173074122273616069054968058145517916907248107303908662664887699489514023406156594234574991619639359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G002082F00AtanPositive.lo) = N3.frac (1698869030511) 1099511627776 := root129_rdn_cert (1698869030511 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1698869030513 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4556532704926373005388308277288620037724423055602878464200727417787096276477588943235046940199178489433896623115622470804038505562221901421643835527038481407500437253789530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1261049377552512034067447565037355268700881174582809666149920581277548801660072642638538459004393366056668270569770807381519864990903190031658872419520079545878453218101428223 rfl
  have hInt17 : (4556532704926373005388308277288620037724423055602878464200727417787096276477588943235046940199178489433896623115622470804038505562221901421643835527038481407500437253789530999 : Int) * 1099511627776 ≤ (1698869030513 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1687948221101122176627435032834628807531091644697387402695576612240258135520898663855799567172013689120565543160748060590683961431284960570084798085748758854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G002082F00AtanPositive.hi) = N3.frac (1698869030513) 1099511627776 := root129_rup_cert (1698869030513 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082F00AtanValue.lo = N3.frac (1698869030511) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G002082F00AtanValue.hi = N3.frac (1698869030513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698869030511 : Int) * 1099511627776 = (1698869030511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082F00AtanPositive.lo) = q11EdgeS001G002082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698869030513 : Int) * 1099511627776 = (1698869030513 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082F00AtanPositive.hi) = q11EdgeS001G002082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082F00 : EV := ⟨⟨((169215372013 : Rat) / 549755813888), ((169215372015 : Rat) / 549755813888)⟩, ⟨((2344841103995 : Rat) / 2199023255552), ((2344841103997 : Rat) / 2199023255552)⟩, ⟨((1698869030511 : Rat) / 1099511627776), ((1698869030513 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G002082F00AtU_exact : edge q11EdgeS001G002082F00U q11EdgeS001G002082Y = q11EdgeS001G002082F00 := by
  refine q11Edge082_exact q11EdgeS001G002082F00U q11EdgeS001G002082Y q11EdgeS001G002082F00LogArgument q11EdgeS001G002082F00AtanArgument q11EdgeS001G002082F00LogValue q11EdgeS001G002082F00AtanValue q11EdgeS001G002082F00
    q11EdgeS001G002082F00LogArgument_exact q11EdgeS001G002082F00AtanArgument_exact q11EdgeS001G002082F00LogValue_exact q11EdgeS001G002082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F00U = N3.frac (3633464938214841050709) (1251329154416355205000) := rfl
  have hBridge5 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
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
  have hInt17 : 0 < (1251329154416355205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251329154416355204999 rfl
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (3633464938214841050709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633464938214841050709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082F00LogValue.lo = N3.frac (2344841103995) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G002082F00LogValue.hi = N3.frac (2344841103997) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2344841103995 : Int) * (2199023255552 : Int) = (2344841103995 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.lo) = N3.frac (2344841103995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2344841103997 : Int) * (2199023255552 : Int) = (2344841103997 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.hi) = N3.frac (2344841103997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082F00AtanValue.lo = N3.frac (1698869030511) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G002082F00AtanValue.hi = N3.frac (1698869030513) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2344841103995 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145817848443 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.lo) - (1 : Rat)) = N3.frac (145817848443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633464938214841050709 : Int) * (145817848443 : Int) * (2751701910911784741373120348160000 : Int) = (529824039683566051305619839696087 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.lo) - (1 : Rat))) = N3.frac (529824039683566051305619839696087) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (1698869030511 : Int) * (4299534235799663658395500544 : Int) = (495550740342493875710859375 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082F00AtanValue.lo) = N3.frac (495550740342493875710859375) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((529824039683566051305619839696087 : Int) * 4299534235799663658395500544 + (495550740342493875710859375 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (846976513502762131760569839696087 : Int) * 2751701910911784741373120348160000 * 4299534235799663658395500544 := rfl
  have hBridge57 : ((q11EdgeS001G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F00AtanValue.lo)) = N3.frac (846976513502762131760569839696087) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2344841103997 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145817848445 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.hi) - (1 : Rat)) = N3.frac (145817848445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550340382182356948274624069632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633464938214841050709 : Int) * (145817848445 : Int) * (550340382182356948274624069632000 : Int) = (105964807938166596236409904359501 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.hi) - (1 : Rat))) = N3.frac (105964807938166596236409904359501) (550340382182356948274624069632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (1698869030513 : Int) * (4299534235799663658395500544 : Int) = (495550740343077264696640625 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082F00AtanValue.hi) = N3.frac (495550740343077264696640625) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550340382182356948274624069632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550340382182356948274624069632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((105964807938166596236409904359501 : Int) * 4299534235799663658395500544 + (495550740343077264696640625 : Int) * 550340382182356948274624069632000) * (550340382182356948274624069632000 : Int) = (169395302702080486117579904359501 : Int) * 550340382182356948274624069632000 * 4299534235799663658395500544 := rfl
  have hBridge77 : ((q11EdgeS001G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F00AtanValue.hi)) = N3.frac (169395302702080486117579904359501) (550340382182356948274624069632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (338430744026 : Int) * 2751701910911784741373120348160000 ≤ (846976513502762131760569839696087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1821956889736828832547038415552512 rfl
  have hInt80 : (846976513502762131760569839696087 : Int) * 1099511627776 < ((338430744026 : Int)+1) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929745021174955908826081932607487 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F00AtanValue.lo))) = N3.frac (338430744026) 1099511627776 := root129_rdn_cert (338430744026 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550340382182356948274624069632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((338430744030 : Int)-1) * 550340382182356948274624069632000 < (169395302702080486117579904359501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393489711466759466231678973771775 rfl
  have hInt84 : (169395302702080486117579904359501 : Int) * 1099511627776 ≤ (338430744030 : Int) * 550340382182356948274624069632000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156850670715597482042945095860224 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F00AtanValue.hi))) = N3.frac (338430744030) 1099511627776 := root129_rup_cert (338430744030 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082F00.g.lo = N3.frac (169215372013) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (338430744026 : Int) * 549755813888 = (169215372013 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F00AtanValue.lo))) = q11EdgeS001G002082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082F00.g.hi = N3.frac (169215372015) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (338430744030 : Int) * 549755813888 = (169215372015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F00AtanValue.hi))) = q11EdgeS001G002082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082F00.l.lo = N3.frac (2344841103995) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2344841103995 : Int) * 2199023255552 = (2344841103995 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.lo) = q11EdgeS001G002082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082F00.l.hi = N3.frac (2344841103997) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2344841103997 : Int) * 2199023255552 = (2344841103997 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F00LogValue.hi) = q11EdgeS001G002082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082F00.a.lo = N3.frac (1698869030511) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698869030511 : Int) * 1099511627776 = (1698869030511 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G002082F00AtanValue.lo = q11EdgeS001G002082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082F00.a.hi = N3.frac (1698869030513) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698869030513 : Int) * 1099511627776 = (1698869030513 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G002082F00AtanValue.hi = q11EdgeS001G002082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082F00_exact : edge (q11EdgeS001G002082X + frequencyEdge 0) q11EdgeS001G002082Y = q11EdgeS001G002082F00 := by
  rw [q11EdgeS001G002082F00U_exact]
  exact q11EdgeS001G002082F00AtU_exact

end Li2Lean.P0.Q11Data
end
