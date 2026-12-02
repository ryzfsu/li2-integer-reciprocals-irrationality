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
def q11EdgeS001G002082E2U : Rat := ((505142052173953038209 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082E2LogArgument : Rat := ((263881266218023106550941989238141813927681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082E2AtanArgument : Rat := ((505142052173953038209 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082E2U_exact : q11EdgeS001G002082X - 2 = q11EdgeS001G002082E2U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 1 - (2 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (505142052173953038209 : Int) * 1251329154416355205000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082X - (2 : Rat)) = N3.frac (505142052173953038209) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082E2U = N3.frac (505142052173953038209) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (505142052173953038209 : Int) * 1251329154416355205000 = (505142052173953038209 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X - (2 : Rat)) = q11EdgeS001G002082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082E2LogArgument_exact : q11EdgeS001G002082E2U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082E2LogArgument := by
  have hBridge1 : q11EdgeS001G002082E2U = N3.frac (505142052173953038209) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (505142052173953038209 : Int) * (505142052173953038209 : Int) * (1565824652692350529045644796730592025000000 : Int) = (255168492874512693375316989238141813927681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082E2U * q11EdgeS001G002082E2U) = N3.frac (255168492874512693375316989238141813927681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2U ^ 2) = (q11EdgeS001G002082E2U * q11EdgeS001G002082E2U) := pow_two q11EdgeS001G002082E2U
  have hBridge8 : (q11EdgeS001G002082E2U ^ 2) = N3.frac (255168492874512693375316989238141813927681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((255168492874512693375316989238141813927681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (263881266218023106550941989238141813927681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082E2U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (263881266218023106550941989238141813927681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082E2LogArgument = N3.frac (263881266218023106550941989238141813927681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (263881266218023106550941989238141813927681 : Int) * 1565824652692350529045644796730592025000000 = (263881266218023106550941989238141813927681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082E2U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082E2AtanArgument_exact : q11EdgeS001G002082E2U / q11EdgeS001G002082Y = q11EdgeS001G002082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G002082E2U = N3.frac (505142052173953038209) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (505142052173953038209 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (505142052173953038209 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082E2U / q11EdgeS001G002082Y) = N3.frac (505142052173953038209) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082E2AtanArgument = N3.frac (505142052173953038209) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (505142052173953038209 : Int) * 93342237725000000000 = (505142052173953038209 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082E2U / q11EdgeS001G002082Y) = q11EdgeS001G002082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082E2LogK : Int := -2
def q11EdgeS001G002082E2LogDown : Rat := ((185295665169 : Rat) / 274877906944)
def q11EdgeS001G002082E2LogUp : Rat := ((741182660677 : Rat) / 1099511627776)
def q11EdgeS001G002082E2LogY : Rat := ((-89582241775 : Rat) / 460173572113)
theorem q11EdgeS001G002082E2LogK_exact : logRed q11EdgeS001G002082E2LogArgument = q11EdgeS001G002082E2LogK := by
  have hBridge1 : q11EdgeS001G002082E2LogArgument = N3.frac (263881266218023106550941989238141813927681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-646476578163875948574442584111519260617279 : Int) * 263881266218023106550941989238141813927681 + (108947740561405049870468808331646607532941 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082E2LogArgument.num = (263881266218023106550941989238141813927681 : Int) ∧ q11EdgeS001G002082E2LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (-646476578163875948574442584111519260617279) (108947740561405049870468808331646607532941) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 263881266218023106550941989238141813927681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (263881266218023106550941989238141813927681 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 263881266218023106550941989238141813927681 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565824652692350529045644796730592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565824652692350529045644796730592025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565824652692350529045644796730592025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195728081586543816130705599591324003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (263881266218023106550941989238141813927681 : Int) * 8 * (195728081586543816130705599591324003125000 : Int) = (263881266218023106550941989238141813927681 : Int) * 1565824652692350529045644796730592025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G002082E2LogArgument / pow2z (-3 : Int)) = N3.frac (263881266218023106550941989238141813927681) (195728081586543816130705599591324003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (195728081586543816130705599591324003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195728081586543816130705599591324003124999 rfl
  have hInt42 : (4 : Int) * 195728081586543816130705599591324003125000 < (263881266218023106550941989238141813927681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8731472307894055130003569349129429283042 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G002082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G002082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 263881266218023106550941989238141813927681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G002082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G002082E2LogDown_exact : rdn (q11EdgeS001G002082E2LogArgument / pow2z q11EdgeS001G002082E2LogK) = q11EdgeS001G002082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G002082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G002082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G002082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G002082E2LogArgument = N3.frac (263881266218023106550941989238141813927681) (1565824652692350529045644796730592025000000) := rfl
  have hInt11 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (263881266218023106550941989238141813927681 : Int) * 4 * (391456163173087632261411199182648006250000 : Int) = (263881266218023106550941989238141813927681 : Int) * 1565824652692350529045644796730592025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082E2LogArgument / pow2z q11EdgeS001G002082E2LogK) = N3.frac (263881266218023106550941989238141813927681) (391456163173087632261411199182648006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (391456163173087632261411199182648006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (741182660676 : Int) * 391456163173087632261411199182648006250000 ≤ (263881266218023106550941989238141813927681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323087194984708280677934173612167029867456 rfl
  have hInt19 : (263881266218023106550941989238141813927681 : Int) * 1099511627776 < ((741182660676 : Int)+1) * 391456163173087632261411199182648006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68368968188379351583477025570480976382543 rfl
  have hBridge20 : (rdn (q11EdgeS001G002082E2LogArgument / pow2z q11EdgeS001G002082E2LogK)) = N3.frac (741182660676) 1099511627776 := root129_rdn_cert (741182660676 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G002082E2LogDown = N3.frac (185295665169) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (741182660676 : Int) * 274877906944 = (185295665169 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G002082E2LogArgument / pow2z q11EdgeS001G002082E2LogK)) = q11EdgeS001G002082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G002082E2LogUp_exact : rup (q11EdgeS001G002082E2LogArgument / pow2z q11EdgeS001G002082E2LogK) = q11EdgeS001G002082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G002082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G002082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G002082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G002082E2LogArgument = N3.frac (263881266218023106550941989238141813927681) (1565824652692350529045644796730592025000000) := rfl
  have hInt18 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (391456163173087632261411199182648006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (263881266218023106550941989238141813927681 : Int) * 4 * (391456163173087632261411199182648006250000 : Int) = (263881266218023106550941989238141813927681 : Int) * 1565824652692350529045644796730592025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G002082E2LogArgument / pow2z q11EdgeS001G002082E2LogK) = N3.frac (263881266218023106550941989238141813927681) (391456163173087632261411199182648006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (391456163173087632261411199182648006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((741182660677 : Int)-1) * 391456163173087632261411199182648006250000 < (263881266218023106550941989238141813927681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323087194984708280677934173612167029867455 rfl
  have hInt26 : (263881266218023106550941989238141813927681 : Int) * 1099511627776 ≤ (741182660677 : Int) * 391456163173087632261411199182648006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68368968188379351583477025570480976382544 rfl
  have hBridge27 : (rup (q11EdgeS001G002082E2LogArgument / pow2z q11EdgeS001G002082E2LogK)) = N3.frac (741182660677) 1099511627776 := root129_rup_cert (741182660677 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G002082E2LogUp = N3.frac (741182660677) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (741182660677 : Int) * 1099511627776 = (741182660677 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G002082E2LogArgument / pow2z q11EdgeS001G002082E2LogK)) = q11EdgeS001G002082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G002082E2LogY_exact : logCoordinate q11EdgeS001G002082E2LogDown = q11EdgeS001G002082E2LogY := by
  have hBridge1 : q11EdgeS001G002082E2LogDown = N3.frac (185295665169) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((185295665169 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89582241775 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082E2LogDown - (1 : Rat)) = N3.frac (-89582241775) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((185295665169 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (460173572113 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082E2LogDown + (1 : Rat)) = N3.frac (460173572113) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-89582241775 : Int) * 274877906944 * (460173572113 : Int) = (-89582241775 : Int) * 274877906944 * (460173572113 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082E2LogDown - (1 : Rat)) / (q11EdgeS001G002082E2LogDown + (1 : Rat))) = N3.frac (-89582241775) (460173572113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082E2LogDown = ((q11EdgeS001G002082E2LogDown - (1 : Rat)) / (q11EdgeS001G002082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082E2LogDown = N3.frac (-89582241775) (460173572113) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt23 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-89582241775 : Int) * 460173572113 = (-89582241775 : Int) * 460173572113 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082E2LogDown = q11EdgeS001G002082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082E2LogH0 : Rat := ((298901647653894840201938731101157125950139784614430078290392447888621762366253865792182618715301819065852634691951764732 : Rat) / 295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357)
def q11EdgeS001G002082E2LogH1 : Rat := ((475355989670579874544362322533338100577322997085419979818917421998412057433822944629554428334151 : Rat) / 1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453)
def q11EdgeS001G002082E2LogH2 : Rat := ((6764109036265201200731392546199763364136767701061206906418297837214722912 : Rat) / 32902831953627705042067300735062748184131769846109432730072318104673630185)
def q11EdgeS001G002082E2LogH3 : Rat := ((4574284056404717053911000480221743251378890520239 : Rat) / 31075629021345641390639564399170964521211488669173)
def q11EdgeS001G002082E2LogH4 : Rat := ((2401581683556533520488084 : Rat) / 20964211930652602717192131)
def q11EdgeS001G002082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082E2LogP1 : Rat := ((8024978041434555150625 : Rat) / 211759716471238411284769)
def q11EdgeS001G002082E2LogP2 : Rat := ((64400272565506788763926983030184716437890625 : Rat) / 44842177519979280505973397401401103205211383361)
def q11EdgeS001G002082E2LogP3 : Rat := ((516810773200592184011934429515380337265067744358006099004150390625 : Rat) / 9495766797583753258893881886020995146935575713162895448794319799328609)
def q11EdgeS001G002082E2LogP4 : Rat := ((4147395106511566348284811128655293361131022193064785401252701186904614501123199462890625 : Rat) / 2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321)
def q11EdgeS001G002082E2LogP5 : Rat := ((33282754658908447962711688954074742391902013283478419204897786567268836761047296557403411184043979644775390625 : Rat) / 425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849)
def q11EdgeS001G002082E2LogP6 : Rat := ((267093375296193932394169371772993217544631571211225674379340132133358434730486730089142715818698229533544531313982069492340087890625 : Rat) / 90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881)
theorem q11EdgeS001G002082E2LogH6_exact : hsum (q11EdgeS001G002082E2LogY ^ 2) 6 0 = q11EdgeS001G002082E2LogH6 := by
  have hBridge1 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt2 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge6 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge8 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082E2LogH5_exact : hsum (q11EdgeS001G002082E2LogY ^ 2) 5 1 = q11EdgeS001G002082E2LogH5 := by
  have hBridge1 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt2 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge6 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge8 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024978041434555150625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 211759716471238411284769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH6)) = q11EdgeS001G002082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 5 0 q11EdgeS001G002082E2LogH6 q11EdgeS001G002082E2LogH5 q11EdgeS001G002082E2LogH6_exact hBridge32
theorem q11EdgeS001G002082E2LogH4_exact : hsum (q11EdgeS001G002082E2LogY ^ 2) 4 2 = q11EdgeS001G002082E2LogH4 := by
  have hBridge1 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt2 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge6 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge8 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E2LogH4 = N3.frac (2401581683556533520488084) (20964211930652602717192131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2329356881183622524132459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024978041434555150625 : Int) * (1 : Int) * (2329356881183622524132459 : Int) = (8024978041434555150625 : Int) * 211759716471238411284769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH5) = N3.frac (8024978041434555150625) (2329356881183622524132459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2329356881183622524132459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20964211930652602717192131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2329356881183622524132459 + (8024978041434555150625 : Int) * 9) * (20964211930652602717192131 : Int) = (2401581683556533520488084 : Int) * 9 * 2329356881183622524132459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH5)) = N3.frac (2401581683556533520488084) (20964211930652602717192131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20964211930652602717192131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20964211930652602717192131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2401581683556533520488084 : Int) * 20964211930652602717192131 = (2401581683556533520488084 : Int) * 20964211930652602717192131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH5)) = q11EdgeS001G002082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 4 1 q11EdgeS001G002082E2LogH5 q11EdgeS001G002082E2LogH4 q11EdgeS001G002082E2LogH5_exact hBridge32
theorem q11EdgeS001G002082E2LogH3_exact : hsum (q11EdgeS001G002082E2LogY ^ 2) 3 3 = q11EdgeS001G002082E2LogH3 := by
  have hBridge1 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt2 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge6 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge8 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E2LogH3 = N3.frac (4574284056404717053911000480221743251378890520239) (31075629021345641390639564399170964521211488669173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E2LogH4 = N3.frac (2401581683556533520488084) (20964211930652602717192131) := rfl
  have hInt19 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20964211930652602717192131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4439375574477948770091366342738709217315926952739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024978041434555150625 : Int) * (2401581683556533520488084 : Int) * (4439375574477948770091366342738709217315926952739 : Int) = (19272640275252611974233448211862004866137652500 : Int) * 211759716471238411284769 * 20964211930652602717192131 := rfl
  have hBridge23 : ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH4) = N3.frac (19272640275252611974233448211862004866137652500) (4439375574477948770091366342738709217315926952739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4439375574477948770091366342738709217315926952739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31075629021345641390639564399170964521211488669173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4439375574477948770091366342738709217315926952739 + (19272640275252611974233448211862004866137652500 : Int) * 7) * (31075629021345641390639564399170964521211488669173 : Int) = (4574284056404717053911000480221743251378890520239 : Int) * 7 * 4439375574477948770091366342738709217315926952739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH4)) = N3.frac (4574284056404717053911000480221743251378890520239) (31075629021345641390639564399170964521211488669173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31075629021345641390639564399170964521211488669173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31075629021345641390639564399170964521211488669173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4574284056404717053911000480221743251378890520239 : Int) * 31075629021345641390639564399170964521211488669173 = (4574284056404717053911000480221743251378890520239 : Int) * 31075629021345641390639564399170964521211488669173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH4)) = q11EdgeS001G002082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 3 2 q11EdgeS001G002082E2LogH4 q11EdgeS001G002082E2LogH3 q11EdgeS001G002082E2LogH4_exact hBridge32
theorem q11EdgeS001G002082E2LogH2_exact : hsum (q11EdgeS001G002082E2LogY ^ 2) 2 4 = q11EdgeS001G002082E2LogH2 := by
  have hBridge1 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt2 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge6 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge8 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E2LogH2 = N3.frac (6764109036265201200731392546199763364136767701061206906418297837214722912) (32902831953627705042067300735062748184131769846109432730072318104673630185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E2LogH3 = N3.frac (4574284056404717053911000480221743251378890520239) (31075629021345641390639564399170964521211488669173) := rfl
  have hInt19 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31075629021345641390639564399170964521211488669173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6580566390725541008413460147012549636826353969221886546014463620934726037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024978041434555150625 : Int) * (4574284056404717053911000480221743251378890520239 : Int) * (6580566390725541008413460147012549636826353969221886546014463620934726037 : Int) = (36708529107932038463586479837442745462082746367864072080766843255999375 : Int) * 211759716471238411284769 * 31075629021345641390639564399170964521211488669173 := rfl
  have hBridge23 : ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH3) = N3.frac (36708529107932038463586479837442745462082746367864072080766843255999375) (6580566390725541008413460147012549636826353969221886546014463620934726037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6580566390725541008413460147012549636826353969221886546014463620934726037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32902831953627705042067300735062748184131769846109432730072318104673630185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6580566390725541008413460147012549636826353969221886546014463620934726037 + (36708529107932038463586479837442745462082746367864072080766843255999375 : Int) * 5) * (32902831953627705042067300735062748184131769846109432730072318104673630185 : Int) = (6764109036265201200731392546199763364136767701061206906418297837214722912 : Int) * 5 * 6580566390725541008413460147012549636826353969221886546014463620934726037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH3)) = N3.frac (6764109036265201200731392546199763364136767701061206906418297837214722912) (32902831953627705042067300735062748184131769846109432730072318104673630185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32902831953627705042067300735062748184131769846109432730072318104673630185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32902831953627705042067300735062748184131769846109432730072318104673630185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6764109036265201200731392546199763364136767701061206906418297837214722912 : Int) * 32902831953627705042067300735062748184131769846109432730072318104673630185 = (6764109036265201200731392546199763364136767701061206906418297837214722912 : Int) * 32902831953627705042067300735062748184131769846109432730072318104673630185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH3)) = q11EdgeS001G002082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 2 3 q11EdgeS001G002082E2LogH3 q11EdgeS001G002082E2LogH2 q11EdgeS001G002082E2LogH3_exact hBridge32
theorem q11EdgeS001G002082E2LogH1_exact : hsum (q11EdgeS001G002082E2LogY ^ 2) 1 5 = q11EdgeS001G002082E2LogH1 := by
  have hBridge1 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt2 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge6 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge8 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E2LogH1 = N3.frac (475355989670579874544362322533338100577322997085419979818917421998412057433822944629554428334151) (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E2LogH2 = N3.frac (6764109036265201200731392546199763364136767701061206906418297837214722912) (32902831953627705042067300735062748184131769846109432730072318104673630185) := rfl
  have hInt19 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32902831953627705042067300735062748184131769846109432730072318104673630185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024978041434555150625 : Int) * (6764109036265201200731392546199763364136767701061206906418297837214722912 : Int) * (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 : Int) = (10856365297179458141882881283566788028934737632355209526479933968761767533321306207498359724000 : Int) * 211759716471238411284769 * 32902831953627705042067300735062748184131769846109432730072318104673630185 := rfl
  have hBridge23 : ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH2) = N3.frac (10856365297179458141882881283566788028934737632355209526479933968761767533321306207498359724000) (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 + (10856365297179458141882881283566788028934737632355209526479933968761767533321306207498359724000 : Int) * 3) * (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 : Int) = (475355989670579874544362322533338100577322997085419979818917421998412057433822944629554428334151 : Int) * 3 * 1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH2)) = N3.frac (475355989670579874544362322533338100577322997085419979818917421998412057433822944629554428334151) (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (475355989670579874544362322533338100577322997085419979818917421998412057433822944629554428334151 : Int) * 1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 = (475355989670579874544362322533338100577322997085419979818917421998412057433822944629554428334151 : Int) * 1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH2)) = q11EdgeS001G002082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 1 4 q11EdgeS001G002082E2LogH2 q11EdgeS001G002082E2LogH1 q11EdgeS001G002082E2LogH2_exact hBridge32
theorem q11EdgeS001G002082E2LogH0_exact : hsum (q11EdgeS001G002082E2LogY ^ 2) 0 6 = q11EdgeS001G002082E2LogH0 := by
  have hBridge1 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt2 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge6 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge8 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082E2LogH0 = N3.frac (298901647653894840201938731101157125950139784614430078290392447888621762366253865792182618715301819065852634691951764732) (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082E2LogH1 = N3.frac (475355989670579874544362322533338100577322997085419979818917421998412057433822944629554428334151) (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453) := rfl
  have hInt19 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8024978041434555150625 : Int) * (475355989670579874544362322533338100577322997085419979818917421998412057433822944629554428334151 : Int) * (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 : Int) = (3814721378970794710646837300191516719874716044055232333767206583251181218317016581463104247668947044809573755636494375 : Int) * 211759716471238411284769 * 1393498873120201249207438323749313937645164778359194310877312464088950869701504915266168205830453 := rfl
  have hBridge23 : ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH1) = N3.frac (3814721378970794710646837300191516719874716044055232333767206583251181218317016581463104247668947044809573755636494375) (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 + (3814721378970794710646837300191516719874716044055232333767206583251181218317016581463104247668947044809573755636494375 : Int) * 1) * (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 : Int) = (298901647653894840201938731101157125950139784614430078290392447888621762366253865792182618715301819065852634691951764732 : Int) * 1 * 295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH1)) = N3.frac (298901647653894840201938731101157125950139784614430078290392447888621762366253865792182618715301819065852634691951764732) (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (298901647653894840201938731101157125950139784614430078290392447888621762366253865792182618715301819065852634691951764732 : Int) * 295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 = (298901647653894840201938731101157125950139784614430078290392447888621762366253865792182618715301819065852634691951764732 : Int) * 295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082E2LogY ^ 2) * q11EdgeS001G002082E2LogH1)) = q11EdgeS001G002082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 0 5 q11EdgeS001G002082E2LogH1 q11EdgeS001G002082E2LogH0 q11EdgeS001G002082E2LogH1_exact hBridge32
theorem q11EdgeS001G002082E2LogP0_exact : (q11EdgeS001G002082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082E2LogP0 := by
  have hBridge1 : q11EdgeS001G002082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082E2LogP1_exact : (q11EdgeS001G002082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082E2LogP1 := by
  have hBridge1 : q11EdgeS001G002082E2LogP1 = N3.frac (8024978041434555150625) (211759716471238411284769) := rfl
  have hBridge2 : q11EdgeS001G002082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt4 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge8 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge10 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8024978041434555150625 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 1 * 211759716471238411284769 := rfl
  have hBridge15 : (q11EdgeS001G002082E2LogP0 * (q11EdgeS001G002082E2LogY ^ 2)) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8024978041434555150625 : Int) * 211759716471238411284769 = (8024978041434555150625 : Int) * 211759716471238411284769 := rfl
  have hBridge19 : (q11EdgeS001G002082E2LogP0 * (q11EdgeS001G002082E2LogY ^ 2)) = q11EdgeS001G002082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 0 q11EdgeS001G002082E2LogP0 q11EdgeS001G002082E2LogP1 q11EdgeS001G002082E2LogP0_exact hBridge19
theorem q11EdgeS001G002082E2LogP2_exact : (q11EdgeS001G002082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082E2LogP2 := by
  have hBridge1 : q11EdgeS001G002082E2LogP2 = N3.frac (64400272565506788763926983030184716437890625) (44842177519979280505973397401401103205211383361) := rfl
  have hBridge2 : q11EdgeS001G002082E2LogP1 = N3.frac (8024978041434555150625) (211759716471238411284769) := rfl
  have hBridge3 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt4 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge8 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge10 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge9.trans hBridge8
  have hInt11 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44842177519979280505973397401401103205211383361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8024978041434555150625 : Int) * (8024978041434555150625 : Int) * (44842177519979280505973397401401103205211383361 : Int) = (64400272565506788763926983030184716437890625 : Int) * 211759716471238411284769 * 211759716471238411284769 := rfl
  have hBridge15 : (q11EdgeS001G002082E2LogP1 * (q11EdgeS001G002082E2LogY ^ 2)) = N3.frac (64400272565506788763926983030184716437890625) (44842177519979280505973397401401103205211383361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44842177519979280505973397401401103205211383361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44842177519979280505973397401401103205211383361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64400272565506788763926983030184716437890625 : Int) * 44842177519979280505973397401401103205211383361 = (64400272565506788763926983030184716437890625 : Int) * 44842177519979280505973397401401103205211383361 := rfl
  have hBridge19 : (q11EdgeS001G002082E2LogP1 * (q11EdgeS001G002082E2LogY ^ 2)) = q11EdgeS001G002082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 1 q11EdgeS001G002082E2LogP1 q11EdgeS001G002082E2LogP2 q11EdgeS001G002082E2LogP1_exact hBridge19
theorem q11EdgeS001G002082E2LogP3_exact : (q11EdgeS001G002082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082E2LogP3 := by
  have hBridge1 : q11EdgeS001G002082E2LogP3 = N3.frac (516810773200592184011934429515380337265067744358006099004150390625) (9495766797583753258893881886020995146935575713162895448794319799328609) := rfl
  have hBridge2 : q11EdgeS001G002082E2LogP2 = N3.frac (64400272565506788763926983030184716437890625) (44842177519979280505973397401401103205211383361) := rfl
  have hBridge3 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt4 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge8 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge10 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge9.trans hBridge8
  have hInt11 : (44842177519979280505973397401401103205211383361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9495766797583753258893881886020995146935575713162895448794319799328609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64400272565506788763926983030184716437890625 : Int) * (8024978041434555150625 : Int) * (9495766797583753258893881886020995146935575713162895448794319799328609 : Int) = (516810773200592184011934429515380337265067744358006099004150390625 : Int) * 44842177519979280505973397401401103205211383361 * 211759716471238411284769 := rfl
  have hBridge15 : (q11EdgeS001G002082E2LogP2 * (q11EdgeS001G002082E2LogY ^ 2)) = N3.frac (516810773200592184011934429515380337265067744358006099004150390625) (9495766797583753258893881886020995146935575713162895448794319799328609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9495766797583753258893881886020995146935575713162895448794319799328609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9495766797583753258893881886020995146935575713162895448794319799328609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (516810773200592184011934429515380337265067744358006099004150390625 : Int) * 9495766797583753258893881886020995146935575713162895448794319799328609 = (516810773200592184011934429515380337265067744358006099004150390625 : Int) * 9495766797583753258893881886020995146935575713162895448794319799328609 := rfl
  have hBridge19 : (q11EdgeS001G002082E2LogP2 * (q11EdgeS001G002082E2LogY ^ 2)) = q11EdgeS001G002082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 2 q11EdgeS001G002082E2LogP2 q11EdgeS001G002082E2LogP3 q11EdgeS001G002082E2LogP2_exact hBridge19
theorem q11EdgeS001G002082E2LogP4_exact : (q11EdgeS001G002082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082E2LogP4 := by
  have hBridge1 : q11EdgeS001G002082E2LogP4 = N3.frac (4147395106511566348284811128655293361131022193064785401252701186904614501123199462890625) (2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321) := rfl
  have hBridge2 : q11EdgeS001G002082E2LogP3 = N3.frac (516810773200592184011934429515380337265067744358006099004150390625) (9495766797583753258893881886020995146935575713162895448794319799328609) := rfl
  have hBridge3 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt4 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge8 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge10 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge9.trans hBridge8
  have hInt11 : (9495766797583753258893881886020995146935575713162895448794319799328609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (516810773200592184011934429515380337265067744358006099004150390625 : Int) * (8024978041434555150625 : Int) * (2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321 : Int) = (4147395106511566348284811128655293361131022193064785401252701186904614501123199462890625 : Int) * 9495766797583753258893881886020995146935575713162895448794319799328609 * 211759716471238411284769 := rfl
  have hBridge15 : (q11EdgeS001G002082E2LogP3 * (q11EdgeS001G002082E2LogY ^ 2)) = N3.frac (4147395106511566348284811128655293361131022193064785401252701186904614501123199462890625) (2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4147395106511566348284811128655293361131022193064785401252701186904614501123199462890625 : Int) * 2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321 = (4147395106511566348284811128655293361131022193064785401252701186904614501123199462890625 : Int) * 2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321 := rfl
  have hBridge19 : (q11EdgeS001G002082E2LogP3 * (q11EdgeS001G002082E2LogY ^ 2)) = q11EdgeS001G002082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 3 q11EdgeS001G002082E2LogP3 q11EdgeS001G002082E2LogP4 q11EdgeS001G002082E2LogP3_exact hBridge19
theorem q11EdgeS001G002082E2LogP5_exact : (q11EdgeS001G002082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082E2LogP5 := by
  have hBridge1 : q11EdgeS001G002082E2LogP5 = N3.frac (33282754658908447962711688954074742391902013283478419204897786567268836761047296557403411184043979644775390625) (425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849) := rfl
  have hBridge2 : q11EdgeS001G002082E2LogP4 = N3.frac (4147395106511566348284811128655293361131022193064785401252701186904614501123199462890625) (2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321) := rfl
  have hBridge3 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt4 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge8 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge10 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge9.trans hBridge8
  have hInt11 : (2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4147395106511566348284811128655293361131022193064785401252701186904614501123199462890625 : Int) * (8024978041434555150625 : Int) * (425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849 : Int) = (33282754658908447962711688954074742391902013283478419204897786567268836761047296557403411184043979644775390625 : Int) * 2010820884733335135941469442639702651724624499796817187413149298829654934634206226935307656321 * 211759716471238411284769 := rfl
  have hBridge15 : (q11EdgeS001G002082E2LogP4 * (q11EdgeS001G002082E2LogY ^ 2)) = N3.frac (33282754658908447962711688954074742391902013283478419204897786567268836761047296557403411184043979644775390625) (425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33282754658908447962711688954074742391902013283478419204897786567268836761047296557403411184043979644775390625 : Int) * 425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849 = (33282754658908447962711688954074742391902013283478419204897786567268836761047296557403411184043979644775390625 : Int) * 425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849 := rfl
  have hBridge19 : (q11EdgeS001G002082E2LogP4 * (q11EdgeS001G002082E2LogY ^ 2)) = q11EdgeS001G002082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 4 q11EdgeS001G002082E2LogP4 q11EdgeS001G002082E2LogP5 q11EdgeS001G002082E2LogP4_exact hBridge19
theorem q11EdgeS001G002082E2LogP6_exact : (q11EdgeS001G002082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082E2LogP6 := by
  have hBridge1 : q11EdgeS001G002082E2LogP6 = N3.frac (267093375296193932394169371772993217544631571211225674379340132133358434730486730089142715818698229533544531313982069492340087890625) (90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881) := rfl
  have hBridge2 : q11EdgeS001G002082E2LogP5 = N3.frac (33282754658908447962711688954074742391902013283478419204897786567268836761047296557403411184043979644775390625) (425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849) := rfl
  have hBridge3 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hInt4 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge8 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge10 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge9.trans hBridge8
  have hInt11 : (425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33282754658908447962711688954074742391902013283478419204897786567268836761047296557403411184043979644775390625 : Int) * (8024978041434555150625 : Int) * (90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881 : Int) = (267093375296193932394169371772993217544631571211225674379340132133358434730486730089142715818698229533544531313982069492340087890625 : Int) * 425810860425575823219757422512215886335158829105880008595418818622468371064843938255006514383308617634982771913874849 * 211759716471238411284769 := rfl
  have hBridge15 : (q11EdgeS001G002082E2LogP5 * (q11EdgeS001G002082E2LogY ^ 2)) = N3.frac (267093375296193932394169371772993217544631571211225674379340132133358434730486730089142715818698229533544531313982069492340087890625) (90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267093375296193932394169371772993217544631571211225674379340132133358434730486730089142715818698229533544531313982069492340087890625 : Int) * 90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881 = (267093375296193932394169371772993217544631571211225674379340132133358434730486730089142715818698229533544531313982069492340087890625 : Int) * 90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881 := rfl
  have hBridge19 : (q11EdgeS001G002082E2LogP5 * (q11EdgeS001G002082E2LogY ^ 2)) = q11EdgeS001G002082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2LogY ^ 2) 5 q11EdgeS001G002082E2LogP5 q11EdgeS001G002082E2LogP6 q11EdgeS001G002082E2LogP5_exact hBridge19
def q11EdgeS001G002082E2LogPositive : QI := ⟨((-978932941365 : Rat) / 549755813888), ((-1957865880091 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082E2LogPositive_exact : logPos q11EdgeS001G002082E2LogArgument q11EdgeS001G002082E2LogK = q11EdgeS001G002082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082E2LogArgument q11EdgeS001G002082E2LogK q11EdgeS001G002082E2LogDown q11EdgeS001G002082E2LogUp q11EdgeS001G002082E2LogY q11EdgeS001G002082E2LogH0 q11EdgeS001G002082E2LogP6 q11EdgeS001G002082E2LogPositive
    q11EdgeS001G002082E2LogDown_exact q11EdgeS001G002082E2LogUp_exact q11EdgeS001G002082E2LogY_exact q11EdgeS001G002082E2LogH0_exact q11EdgeS001G002082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E2LogDown = N3.frac (185295665169) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G002082E2LogUp = N3.frac (741182660677) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082E2LogY = N3.frac (-89582241775) (460173572113) := rfl
  have hBridge7 : q11EdgeS001G002082E2LogH0 = N3.frac (298901647653894840201938731101157125950139784614430078290392447888621762366253865792182618715301819065852634691951764732) (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357) := rfl
  have hBridge8 : q11EdgeS001G002082E2LogP6 = N3.frac (267093375296193932394169371772993217544631571211225674379340132133358434730486730089142715818698229533544531313982069492340087890625) (90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (185295665169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185295665168 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (460173572113 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460173572112 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-89582241775 : Int) * 1 < (0 : Int) * 460173572113 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89582241774 rfl
  have hBridge16 : q11EdgeS001G002082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082E2LogY) = N3.frac (89582241775) (460173572113) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-89582241775) (460173572113))
  have hInt18 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-89582241775 : Int) * (298901647653894840201938731101157125950139784614430078290392447888621762366253865792182618715301819065852634691951764732 : Int) * (135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341 : Int) = (-26776279667077069095395065233240569639129548780376300427242114926392602987820349906423705254706807447654515367495175634859942079300 : Int) * 460173572113 * 295086926274924045491291893800965609230265068570374845956625241305370581147936849210719514467632872021043060936315270357 := rfl
  have hBridge22 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0) = N3.frac (-26776279667077069095395065233240569639129548780376300427242114926392602987820349906423705254706807447654515367495175634859942079300) (135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26776279667077069095395065233240569639129548780376300427242114926392602987820349906423705254706807447654515367495175634859942079300 : Int) * (135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341 : Int) = (-53552559334154138190790130466481139278259097560752600854484229852785205975640699812847410509413614895309030734990351269719884158600 : Int) * 1 * 135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0)) = N3.frac (-53552559334154138190790130466481139278259097560752600854484229852785205975640699812847410509413614895309030734990351269719884158600) (135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41493660979840032049340561563018761104230302185415846189648889478356517244583304017943360520052465467670037706250448773615744565623231641757184588793553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89582241775 : Int) * (267093375296193932394169371772993217544631571211225674379340132133358434730486730089142715818698229533544531313982069492340087890625 : Int) * (41493660979840032049340561563018761104230302185415846189648889478356517244583304017943360520052465467670037706250448773615744565623231641757184588793553 : Int) = (23926823322284457089022485262468138829518357265542147956337470781730961842762019218274750070950741863838431676898200187277661263942718505859375 : Int) * 460173572113 * 90169587074094008836230904986705035813600858283271750346495738545373263610531995587858846049995274096315491436711185668149105670767165874881 := rfl
  have hBridge32 : ((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) = N3.frac (23926823322284457089022485262468138829518357265542147956337470781730961842762019218274750070950741863838431676898200187277661263942718505859375) (41493660979840032049340561563018761104230302185415846189648889478356517244583304017943360520052465467670037706250448773615744565623231641757184588793553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (460173572113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-89582241775 : Int) * (-89582241775 : Int) * (211759716471238411284769 : Int) = (8024978041434555150625 : Int) * 460173572113 * 460173572113 := rfl
  have hBridge37 : (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) = N3.frac (8024978041434555150625) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082E2LogY ^ 2) = (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogY) := pow_two q11EdgeS001G002082E2LogY
  have hBridge39 : (q11EdgeS001G002082E2LogY ^ 2) = N3.frac (8024978041434555150625) (211759716471238411284769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 211759716471238411284769 - (8024978041434555150625 : Int) * 1) * (211759716471238411284769 : Int) = (203734738429803856134144 : Int) * 1 * 211759716471238411284769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2)) = N3.frac (203734738429803856134144) (211759716471238411284769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (41493660979840032049340561563018761104230302185415846189648889478356517244583304017943360520052465467670037706250448773615744565623231641757184588793553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (211759716471238411284769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (39921191372443420290555394247877117540633743874944198753368296821426145754248355014227542065754120812389639782059121289143969191006478682467834609532928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (203734738429803856134144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23926823322284457089022485262468138829518357265542147956337470781730961842762019218274750070950741863838431676898200187277661263942718505859375 : Int) * 211759716471238411284769 * (39921191372443420290555394247877117540633743874944198753368296821426145754248355014227542065754120812389639782059121289143969191006478682467834609532928 : Int) = (23926823322284457089022485262468138829518357265542147956337470781730961842762019218274750070950741863838431676898200187277661263942718505859375 : Int) * 41493660979840032049340561563018761104230302185415846189648889478356517244583304017943360520052465467670037706250448773615744565623231641757184588793553 * (203734738429803856134144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2))) = N3.frac (23926823322284457089022485262468138829518357265542147956337470781730961842762019218274750070950741863838431676898200187277661263942718505859375) (39921191372443420290555394247877117540633743874944198753368296821426145754248355014227542065754120812389639782059121289143969191006478682467834609532928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39921191372443420290555394247877117540633743874944198753368296821426145754248355014227542065754120812389639782059121289143969191006478682467834609532928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19960595686221710145277697123938558770316871937472099376684148410713072877124177507113771032877060406194819891029560644571984595503239341233917304766464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23926823322284457089022485262468138829518357265542147956337470781730961842762019218274750070950741863838431676898200187277661263942718505859375 : Int) * (19960595686221710145277697123938558770316871937472099376684148410713072877124177507113771032877060406194819891029560644571984595503239341233917304766464 : Int) = (23926823322284457089022485262468138829518357265542147956337470781730961842762019218274750070950741863838431676898200187277661263942718505859375 : Int) * 1 * 39921191372443420290555394247877117540633743874944198753368296821426145754248355014227542065754120812389639782059121289143969191006478682467834609532928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2)))) = N3.frac (23926823322284457089022485262468138829518357265542147956337470781730961842762019218274750070950741863838431676898200187277661263942718505859375) (19960595686221710145277697123938558770316871937472099376684148410713072877124177507113771032877060406194819891029560644571984595503239341233917304766464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G002082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G002082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G002082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G002082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((741182660677 : Int) * 274877906944 - (185295665169 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G002082E2LogUp - q11EdgeS001G002082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (741182660676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (185295665169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (741182660676 : Int) = (1 : Int) * 1099511627776 * (185295665169 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082E2LogUp - q11EdgeS001G002082E2LogDown) / q11EdgeS001G002082E2LogDown) = N3.frac (1) (741182660676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19960595686221710145277697123938558770316871937472099376684148410713072877124177507113771032877060406194819891029560644571984595503239341233917304766464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (512321955946357227062127559514423008438133046395117217334893142541635537179520556015920123177177883759000377203092056544014271284583143091670544155672576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-53552559334154138190790130466481139278259097560752600854484229852785205975640699812847410509413614895309030734990351269719884158600 : Int) * 19960595686221710145277697123938558770316871937472099376684148410713072877124177507113771032877060406194819891029560644571984595503239341233917304766464 - (23926823322284457089022485262468138829518357265542147956337470781730961842762019218274750070950741863838431676898200187277661263942718505859375 : Int) * 135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341) * (512321955946357227062127559514423008438133046395117217334893142541635537179520556015920123177177883759000377203092056544014271284583143091670544155672576 : Int) = (-202046605580611507931012488537754661875564637587653267295977560262009644150807997593183488354431006942998334173794641308943613137855701677583473172080225 : Int) * 135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341 * 19960595686221710145277697123938558770316871937472099376684148410713072877124177507113771032877060406194819891029560644571984595503239341233917304766464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2))))) = N3.frac (-202046605580611507931012488537754661875564637587653267295977560262009644150807997593183488354431006942998334173794641308943613137855701677583473172080225) (512321955946357227062127559514423008438133046395117217334893142541635537179520556015920123177177883759000377203092056544014271284583143091670544155672576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (512321955946357227062127559514423008438133046395117217334893142541635537179520556015920123177177883759000377203092056544014271284583143091670544155672576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (244294145558527577906669406659327987879816554257925614039846965094392555799255636222801267231549207572460354424997356674201141016284534021220466688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-202046605580611507931012488537754661875564637587653267295977560262009644150807997593183488354431006942998334173794641308943613137855701677583473172080225 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 512321955946357227062127559514423008438133046395117217334893142541635537179520556015920123177177883759000377203092056544014271284583143091670544155672576) * (244294145558527577906669406659327987879816554257925614039846965094392555799255636222801267231549207572460354424997356674201141016284534021220466688000000000000000000000 : Int) = (-435006925672035001106507882560582454667548413907089359461862504224818631446472469105558484472231663383327123185745973666877688996760994738171917103025886100292389038293 : Int) * 512321955946357227062127559514423008438133046395117217334893142541635537179520556015920123177177883759000377203092056544014271284583143091670544155672576 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2))))) + ((q11EdgeS001G002082E2LogK : Rat) * L2.hi)) = N3.frac (-435006925672035001106507882560582454667548413907089359461862504224818631446472469105558484472231663383327123185745973666877688996760994738171917103025886100292389038293) (244294145558527577906669406659327987879816554257925614039846965094392555799255636222801267231549207572460354424997356674201141016284534021220466688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19960595686221710145277697123938558770316871937472099376684148410713072877124177507113771032877060406194819891029560644571984595503239341233917304766464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-53552559334154138190790130466481139278259097560752600854484229852785205975640699812847410509413614895309030734990351269719884158600 : Int) * 19960595686221710145277697123938558770316871937472099376684148410713072877124177507113771032877060406194819891029560644571984595503239341233917304766464 + (23926823322284457089022485262468138829518357265542147956337470781730961842762019218274750070950741863838431676898200187277661263942718505859375 : Int) * 135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341) * (1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728 : Int) = (-606139813057103732161231073903801255206600533017132782994441895510058432065855868994199505448981509902580755490265445684508010572807270385571769613896925 : Int) * 135791204947777274711484702805550985448156360953874278991262351949952975378068836001439043623487602237384759055255728364130030754341 * 19960595686221710145277697123938558770316871937472099376684148410713072877124177507113771032877060406194819891029560644571984595503239341233917304766464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2))))) = N3.frac (-606139813057103732161231073903801255206600533017132782994441895510058432065855868994199505448981509902580755490265445684508010572807270385571769613896925) (1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (741182660676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-606139813057103732161231073903801255206600533017132782994441895510058432065855868994199505448981509902580755490265445684508010572807270385571769613896925 : Int) * 741182660676 + (1 : Int) * 1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728) * (1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728 : Int) = (-606139813055030065372483920898368954285163658600206903976517410558012026123167549499135687186713178875734900951346249351312763603062921722171347196005597 : Int) * 1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728 * 741182660676 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2))))) + ((q11EdgeS001G002082E2LogUp - q11EdgeS001G002082E2LogDown) / q11EdgeS001G002082E2LogDown)) = N3.frac (-606139813055030065372483920898368954285163658600206903976517410558012026123167549499135687186713178875734900951346249351312763603062921722171347196005597) (1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (732882436675582733720008219977983963639449662773776842119540895283177667397766908668403801694647622717381063274992070022603423048853602063661400064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-606139813055030065372483920898368954285163658600206903976517410558012026123167549499135687186713178875734900951346249351312763603062921722171347196005597 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728) * (732882436675582733720008219977983963639449662773776842119540895283177667397766908668403801694647622717381063274992070022603423048853602063661400064000000000000000000000 : Int) = (-1305020775258099642514189806143044792751775958274079016285156037747322520300117536760957703296695597979382565889644564926265506568471529608534326048561216546273770096001 : Int) * 1536965867839071681186382678543269025314399139185351652004679427624906611538561668047760369531533651277001131609276169632042813853749429275011632467017728 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2))))) + ((q11EdgeS001G002082E2LogUp - q11EdgeS001G002082E2LogDown) / q11EdgeS001G002082E2LogDown)) + ((q11EdgeS001G002082E2LogK : Rat) * L2.lo)) = N3.frac (-1305020775258099642514189806143044792751775958274079016285156037747322520300117536760957703296695597979382565889644564926265506568471529608534326048561216546273770096001) (732882436675582733720008219977983963639449662773776842119540895283177667397766908668403801694647622717381063274992070022603423048853602063661400064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (244294145558527577906669406659327987879816554257925614039846965094392555799255636222801267231549207572460354424997356674201141016284534021220466688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1957865882730 : Int) * 244294145558527577906669406659327987879816554257925614039846965094392555799255636222801267231549207572460354424997356674201141016284534021220466688000000000000000000000 ≤ (-435006925672035001106507882560582454667548413907089359461862504224818631446472469105558484472231663383327123185745973666877688996760994738171917103025886100292389038293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225058408227700322189473712729893654389654782600630295714368512966850970860085990028656111316991581575284995544754569095362790111150067565153177042742538962604373573632 rfl
  have hInt115 : (-435006925672035001106507882560582454667548413907089359461862504224818631446472469105558484472231663383327123185745973666877688996760994738171917103025886100292389038293 : Int) * 1099511627776 < ((-1957865882730 : Int)+1) * 244294145558527577906669406659327987879816554257925614039846965094392555799255636222801267231549207572460354424997356674201141016284534021220466688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19235737330827255717195693929434333490161771657295318325478452127541584939169646194145155914557625997175358880242787578838350905134466456067289645257461037395626426367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2))))) + ((q11EdgeS001G002082E2LogK : Rat) * L2.hi))) = N3.frac (-1957865882730) 1099511627776 := root129_rdn_cert (-1957865882730 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (732882436675582733720008219977983963639449662773776842119540895283177667397766908668403801694647622717381063274992070022603423048853602063661400064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1957865880091 : Int)-1) * 732882436675582733720008219977983963639449662773776842119540895283177667397766908668403801694647622717381063274992070022603423048853602063661400064000000000000000000000 < (-1305020775258099642514189806143044792751775958274079016285156037747322520300117536760957703296695597979382565889644564926265506568471529608534326048561216546273770096001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278643172502651786504845455427891180318332152246741964871170861283527187374470041293690481096226525468419824975836656774203995842617552967603898311702214413548701876223 rfl
  have hInt119 : (-1305020775258099642514189806143044792751775958274079016285156037747322520300117536760957703296695597979382565889644564926265506568471529608534326048561216546273770096001 : Int) * 1099511627776 ≤ (-1957865880091 : Int) * 732882436675582733720008219977983963639449662773776842119540895283177667397766908668403801694647622717381063274992070022603423048853602063661400064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454239264172930947215162764550092783321117510527034877248370033999650480023296867374713320598421097248961238299155413248399427206236049096057501752297785586451298123776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2))))) + ((q11EdgeS001G002082E2LogUp - q11EdgeS001G002082E2LogDown) / q11EdgeS001G002082E2LogDown)) + ((q11EdgeS001G002082E2LogK : Rat) * L2.lo))) = N3.frac (-1957865880091) 1099511627776 := root129_rup_cert (-1957865880091 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082E2LogPositive.lo = N3.frac (-978932941365) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G002082E2LogPositive.hi = N3.frac (-1957865880091) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1957865882730 : Int) * 549755813888 = (-978932941365 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2))))) + ((q11EdgeS001G002082E2LogK : Rat) * L2.hi))) = q11EdgeS001G002082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1957865880091 : Int) * 1099511627776 = (-1957865880091 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082E2LogY * q11EdgeS001G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082E2LogY) * q11EdgeS001G002082E2LogP6) / ((1 : Rat) - (q11EdgeS001G002082E2LogY ^ 2))))) + ((q11EdgeS001G002082E2LogUp - q11EdgeS001G002082E2LogDown) / q11EdgeS001G002082E2LogDown)) + ((q11EdgeS001G002082E2LogK : Rat) * L2.lo))) = q11EdgeS001G002082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082E2LogValue : QI := ⟨((-978932941365 : Rat) / 549755813888), ((-1957865880091 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082E2LogValue_exact : logI q11EdgeS001G002082E2LogArgument = q11EdgeS001G002082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082E2LogArgument q11EdgeS001G002082E2LogK q11EdgeS001G002082E2LogPositive q11EdgeS001G002082E2LogValue q11EdgeS001G002082E2LogK_exact q11EdgeS001G002082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E2LogArgument = N3.frac (263881266218023106550941989238141813927681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (263881266218023106550941989238141813927681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263881266218023106550941989238141813927680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082E2LogPositive.lo = N3.frac (-978932941365) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G002082E2LogPositive.hi = N3.frac (-1957865880091) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G002082E2LogValue.lo = N3.frac (-978932941365) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G002082E2LogValue.hi = N3.frac (-1957865880091) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-978932941365 : Int) * 549755813888 = (-978932941365 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G002082E2LogPositive.lo = q11EdgeS001G002082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1957865880091 : Int) * 1099511627776 = (-1957865880091 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G002082E2LogPositive.hi = q11EdgeS001G002082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082E2AtanMagnitude : Rat := ((505142052173953038209 : Rat) / 93342237725000000000)
def q11EdgeS001G002082E2AtanReduced : Rat := ((93342237725000000000 : Rat) / 505142052173953038209)
def q11EdgeS001G002082E2AtanRatio : Rat := ((-7751358898467825777 : Rat) / 124347673318871303108)
def q11EdgeS001G002082E2AtanDown : Rat := ((-17134838579 : Rat) / 274877906944)
def q11EdgeS001G002082E2AtanUp : Rat := ((-68539354315 : Rat) / 1099511627776)
def q11EdgeS001G002082E2AtanIndex : Nat := 1
theorem q11EdgeS001G002082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082E2AtanArgument = q11EdgeS001G002082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082E2AtanArgument = N3.frac (505142052173953038209) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (505142052173953038209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505142052173953038209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082E2AtanMagnitude = N3.frac (505142052173953038209) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (505142052173953038209 : Int) * 93342237725000000000 = (505142052173953038209 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082E2AtanArgument = q11EdgeS001G002082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082E2AtanMagnitude = q11EdgeS001G002082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G002082E2AtanMagnitude = N3.frac (505142052173953038209) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (505142052173953038209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411799814448953038208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (505142052173953038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (505142052173953038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (505142052173953038209 : Int) = (93342237725000000000 : Int) * 1 * (505142052173953038209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082E2AtanMagnitude) = N3.frac (93342237725000000000) (505142052173953038209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082E2AtanReduced = N3.frac (93342237725000000000) (505142052173953038209) := rfl
  have hInt14 : (505142052173953038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (505142052173953038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 505142052173953038209 = (93342237725000000000 : Int) * 505142052173953038209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082E2AtanMagnitude) = q11EdgeS001G002082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082E2AtanIndex_exact : atIdx q11EdgeS001G002082E2AtanReduced = q11EdgeS001G002082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G002082E2AtanReduced = N3.frac (93342237725000000000) (505142052173953038209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (505142052173953038209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505142052173953038208 rfl
  have hInt12 : (1 : Int) * 505142052173953038209 ≤ (93342237725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241595849626046961791 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G002082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (505142052173953038209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505142052173953038208 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (93342237725000000000 : Int) * 8 < (3 : Int) * 505142052173953038209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768688254721859114626 rfl
  have hBridge25 : q11EdgeS001G002082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G002082E2AtanIndex]
theorem q11EdgeS001G002082E2AtanRatio_exact : (q11EdgeS001G002082E2AtanReduced - (q11EdgeS001G002082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082E2AtanReduced * ((q11EdgeS001G002082E2AtanIndex : Rat) / 4)) = q11EdgeS001G002082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G002082E2AtanReduced = N3.frac (93342237725000000000) (505142052173953038209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G002082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G002082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G002082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (505142052173953038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2020568208695812152836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 4 - (1 : Int) * 505142052173953038209) * (2020568208695812152836 : Int) = (-131773101273953038209 : Int) * 505142052173953038209 * 4 := rfl
  have hBridge16 : (q11EdgeS001G002082E2AtanReduced - ((q11EdgeS001G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-131773101273953038209) (2020568208695812152836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (505142052173953038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505142052173953038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (1 : Int) * (505142052173953038209 : Int) = (23335559431250000000 : Int) * 505142052173953038209 * 4 := rfl
  have hBridge22 : (q11EdgeS001G002082E2AtanReduced * ((q11EdgeS001G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (23335559431250000000) (505142052173953038209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (505142052173953038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (505142052173953038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 505142052173953038209 + (23335559431250000000 : Int) * 1) * (505142052173953038209 : Int) = (528477611605203038209 : Int) * 1 * 505142052173953038209 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082E2AtanReduced * ((q11EdgeS001G002082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (528477611605203038209) (505142052173953038209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2020568208695812152836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (505142052173953038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124347673318871303108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (528477611605203038209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-131773101273953038209 : Int) * 505142052173953038209 * (124347673318871303108 : Int) = (-7751358898467825777 : Int) * 2020568208695812152836 * (528477611605203038209 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082E2AtanReduced - ((q11EdgeS001G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082E2AtanReduced * ((q11EdgeS001G002082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7751358898467825777) (124347673318871303108) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082E2AtanRatio = N3.frac (-7751358898467825777) (124347673318871303108) := rfl
  have hInt35 : (124347673318871303108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (124347673318871303108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7751358898467825777 : Int) * 124347673318871303108 = (-7751358898467825777 : Int) * 124347673318871303108 := rfl
  have hBridge38 : ((q11EdgeS001G002082E2AtanReduced - ((q11EdgeS001G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082E2AtanReduced * ((q11EdgeS001G002082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082E2AtanDown_exact : rdn q11EdgeS001G002082E2AtanRatio = q11EdgeS001G002082E2AtanDown := by
  have hBridge1 : q11EdgeS001G002082E2AtanRatio = N3.frac (-7751358898467825777) (124347673318871303108) := rfl
  have hInt2 : 0 < (124347673318871303108 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-68539354316 : Int) * 124347673318871303108 ≤ (-7751358898467825777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41998460491002032176 rfl
  have hInt4 : (-7751358898467825777 : Int) * 1099511627776 < ((-68539354316 : Int)+1) * 124347673318871303108 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82349212827869270931 rfl
  have hBridge5 : (rdn q11EdgeS001G002082E2AtanRatio) = N3.frac (-68539354316) 1099511627776 := root129_rdn_cert (-68539354316 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-68539354316 : Int) * 274877906944 = (-17134838579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082E2AtanRatio) = q11EdgeS001G002082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082E2AtanUp_exact : rup q11EdgeS001G002082E2AtanRatio = q11EdgeS001G002082E2AtanUp := by
  have hBridge1 : q11EdgeS001G002082E2AtanRatio = N3.frac (-7751358898467825777) (124347673318871303108) := rfl
  have hInt2 : 0 < (124347673318871303108 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-68539354315 : Int)-1) * 124347673318871303108 < (-7751358898467825777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41998460491002032175 rfl
  have hInt4 : (-7751358898467825777 : Int) * 1099511627776 ≤ (-68539354315 : Int) * 124347673318871303108 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82349212827869270932 rfl
  have hBridge5 : (rup q11EdgeS001G002082E2AtanRatio) = N3.frac (-68539354315) 1099511627776 := root129_rup_cert (-68539354315 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082E2AtanUp = N3.frac (-68539354315) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-68539354315 : Int) * 1099511627776 = (-68539354315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082E2AtanRatio) = q11EdgeS001G002082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082E2AtanH0 : Rat := ((8521970159772768149488972103972955728793856988005015812606899063167013391248675492209796126080207852766766549054431533 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G002082E2AtanH1 : Rat := ((37556900505301042754172733695294370624571059520375266089727989572707470994820949192115419996827 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G002082E2AtanH2 : Rat := ((298104681628337217061575020865485532911852989442517915985883200748928733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G002082E2AtanH3 : Rat := ((563487349666343465423709369819466625413934081455 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G002082E2AtanH4 : Rat := ((828494076746902076957327 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G002082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082E2AtanP1 : Rat := ((293602693128386739241 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G002082E2AtanP2 : Rat := ((86202541412241633789775906838936529256081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G002082E2AtanP3 : Rat := ((25309298313145430053602972637080656208813520993483039060574521 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G002082E2AtanP4 : Rat := ((7430878145929233847283450609854921821614152434664764883794255689011251631275478561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G002082E2AtanP5 : Rat := ((2181725835953696259842233924975988975792527034482098428438355986610540758081891882672965519248592912201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G002082E2AtanP6 : Rat := ((640560581103786111189647579771392190355814000420413788573065288575937817654803755017485031212218805682879421767910594379441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G002082E2AtanH6_exact : hsum (-q11EdgeS001G002082E2AtanDown ^ 2) 6 0 = q11EdgeS001G002082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge8 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (-293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082E2AtanH5_exact : hsum (-q11EdgeS001G002082E2AtanDown ^ 2) 5 1 = q11EdgeS001G002082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge8 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (-293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-293602693128386739241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH6)) = q11EdgeS001G002082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E2AtanDown ^ 2) 5 0 q11EdgeS001G002082E2AtanH6 q11EdgeS001G002082E2AtanH5 q11EdgeS001G002082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_337f56009344fda3 : q11EdgeS001G002082E2AtanH4 = N3.frac (828494076746902076957327) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanH4_exact : hsum (-q11EdgeS001G002082E2AtanDown ^ 2) 4 2 = q11EdgeS001G002082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge8 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (-293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E2AtanH4 = N3.frac (828494076746902076957327) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_337f56009344fda3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-293602693128386739241 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-293602693128386739241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH5) = N3.frac (-293602693128386739241) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-293602693128386739241 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828494076746902076957327 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH5)) = N3.frac (828494076746902076957327) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828494076746902076957327 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828494076746902076957327 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH5)) = q11EdgeS001G002082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E2AtanDown ^ 2) 4 1 q11EdgeS001G002082E2AtanH5 q11EdgeS001G002082E2AtanH4 q11EdgeS001G002082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c90145fd7a317ec : q11EdgeS001G002082E2AtanH3 = N3.frac (563487349666343465423709369819466625413934081455) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanH3_exact : hsum (-q11EdgeS001G002082E2AtanDown ^ 2) 3 3 = q11EdgeS001G002082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge8 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (-293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E2AtanH3 = N3.frac (563487349666343465423709369819466625413934081455) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2c90145fd7a317ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E2AtanH4 = N3.frac (828494076746902076957327) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_337f56009344fda3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-293602693128386739241 : Int) * (828494076746902076957327 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-243248092173806782195982011790492656233368807 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH4) = N3.frac (-243248092173806782195982011790492656233368807) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-243248092173806782195982011790492656233368807 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563487349666343465423709369819466625413934081455 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH4)) = N3.frac (563487349666343465423709369819466625413934081455) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563487349666343465423709369819466625413934081455 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563487349666343465423709369819466625413934081455 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH4)) = q11EdgeS001G002082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E2AtanDown ^ 2) 3 2 q11EdgeS001G002082E2AtanH4 q11EdgeS001G002082E2AtanH3 q11EdgeS001G002082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a16b4357c09baa88 : q11EdgeS001G002082E2AtanH2 = N3.frac (298104681628337217061575020865485532911852989442517915985883200748928733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanH2_exact : hsum (-q11EdgeS001G002082E2AtanDown ^ 2) 2 4 = q11EdgeS001G002082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge8 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (-293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E2AtanH2 = N3.frac (298104681628337217061575020865485532911852989442517915985883200748928733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a16b4357c09baa88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E2AtanH3 = N3.frac (563487349666343465423709369819466625413934081455) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2c90145fd7a317ec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-293602693128386739241 : Int) * (563487349666343465423709369819466625413934081455 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-165441403405815396338568483877626399487133582922390336918725938875655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH3) = N3.frac (-165441403405815396338568483877626399487133582922390336918725938875655) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-165441403405815396338568483877626399487133582922390336918725938875655 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298104681628337217061575020865485532911852989442517915985883200748928733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH3)) = N3.frac (298104681628337217061575020865485532911852989442517915985883200748928733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298104681628337217061575020865485532911852989442517915985883200748928733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298104681628337217061575020865485532911852989442517915985883200748928733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH3)) = q11EdgeS001G002082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E2AtanDown ^ 2) 2 3 q11EdgeS001G002082E2AtanH3 q11EdgeS001G002082E2AtanH2 q11EdgeS001G002082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6aa78c595a5d3200 : q11EdgeS001G002082E2AtanH1 = N3.frac (37556900505301042754172733695294370624571059520375266089727989572707470994820949192115419996827) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanH1_exact : hsum (-q11EdgeS001G002082E2AtanDown ^ 2) 1 5 = q11EdgeS001G002082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge8 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (-293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E2AtanH1 = N3.frac (37556900505301042754172733695294370624571059520375266089727989572707470994820949192115419996827) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6aa78c595a5d3200
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E2AtanH2 = N3.frac (298104681628337217061575020865485532911852989442517915985883200748928733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a16b4357c09baa88
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-293602693128386739241 : Int) * (298104681628337217061575020865485532911852989442517915985883200748928733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-87524337360260120068142626510937791660076394571235822027885931361495424805513138153763511653 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH2) = N3.frac (-87524337360260120068142626510937791660076394571235822027885931361495424805513138153763511653) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-87524337360260120068142626510937791660076394571235822027885931361495424805513138153763511653 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37556900505301042754172733695294370624571059520375266089727989572707470994820949192115419996827 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH2)) = N3.frac (37556900505301042754172733695294370624571059520375266089727989572707470994820949192115419996827) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37556900505301042754172733695294370624571059520375266089727989572707470994820949192115419996827 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37556900505301042754172733695294370624571059520375266089727989572707470994820949192115419996827 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH2)) = q11EdgeS001G002082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E2AtanDown ^ 2) 1 4 q11EdgeS001G002082E2AtanH2 q11EdgeS001G002082E2AtanH1 q11EdgeS001G002082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c85550f84badacac : q11EdgeS001G002082E2AtanH0 = N3.frac (8521970159772768149488972103972955728793856988005015812606899063167013391248675492209796126080207852766766549054431533) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanH0_exact : hsum (-q11EdgeS001G002082E2AtanDown ^ 2) 0 6 = q11EdgeS001G002082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge8 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (-293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082E2AtanH0 = N3.frac (8521970159772768149488972103972955728793856988005015812606899063167013391248675492209796126080207852766766549054431533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c85550f84badacac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082E2AtanH1 = N3.frac (37556900505301042754172733695294370624571059520375266089727989572707470994820949192115419996827) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6aa78c595a5d3200
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-293602693128386739241 : Int) * (37556900505301042754172733695294370624571059520375266089727989572707470994820949192115419996827 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-11026807133911254920207517714395635868724047755157481420653227189950729891189180824605909743306690695418825096388307 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH1) = N3.frac (-11026807133911254920207517714395635868724047755157481420653227189950729891189180824605909743306690695418825096388307) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-11026807133911254920207517714395635868724047755157481420653227189950729891189180824605909743306690695418825096388307 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8521970159772768149488972103972955728793856988005015812606899063167013391248675492209796126080207852766766549054431533 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH1)) = N3.frac (8521970159772768149488972103972955728793856988005015812606899063167013391248675492209796126080207852766766549054431533) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8521970159772768149488972103972955728793856988005015812606899063167013391248675492209796126080207852766766549054431533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8521970159772768149488972103972955728793856988005015812606899063167013391248675492209796126080207852766766549054431533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082E2AtanDown ^ 2)) * q11EdgeS001G002082E2AtanH1)) = q11EdgeS001G002082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082E2AtanDown ^ 2) 0 5 q11EdgeS001G002082E2AtanH1 q11EdgeS001G002082E2AtanH0 q11EdgeS001G002082E2AtanH1_exact hBridge33
theorem q11EdgeS001G002082E2AtanP0_exact : (q11EdgeS001G002082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G002082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c65a78018ab93d04 : q11EdgeS001G002082E2AtanP1 = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanP1_exact : (q11EdgeS001G002082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G002082E2AtanP1 = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c65a78018ab93d04
  have hBridge2 : q11EdgeS001G002082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge10 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (293602693128386739241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E2AtanP0 * (q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (293602693128386739241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (293602693128386739241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E2AtanP0 * (q11EdgeS001G002082E2AtanDown ^ 2)) = q11EdgeS001G002082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2AtanDown ^ 2) 0 q11EdgeS001G002082E2AtanP0 q11EdgeS001G002082E2AtanP1 q11EdgeS001G002082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0d969e38ce623ade : q11EdgeS001G002082E2AtanP2 = N3.frac (86202541412241633789775906838936529256081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanP2_exact : (q11EdgeS001G002082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G002082E2AtanP2 = N3.frac (86202541412241633789775906838936529256081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0d969e38ce623ade
  have hBridge2 : q11EdgeS001G002082E2AtanP1 = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c65a78018ab93d04
  have hBridge3 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge10 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (293602693128386739241 : Int) * (293602693128386739241 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (86202541412241633789775906838936529256081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E2AtanP1 * (q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (86202541412241633789775906838936529256081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86202541412241633789775906838936529256081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (86202541412241633789775906838936529256081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E2AtanP1 * (q11EdgeS001G002082E2AtanDown ^ 2)) = q11EdgeS001G002082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2AtanDown ^ 2) 1 q11EdgeS001G002082E2AtanP1 q11EdgeS001G002082E2AtanP2 q11EdgeS001G002082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_07ee0e9e1c1b6b7c : q11EdgeS001G002082E2AtanP3 = N3.frac (25309298313145430053602972637080656208813520993483039060574521) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanP3_exact : (q11EdgeS001G002082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G002082E2AtanP3 = N3.frac (25309298313145430053602972637080656208813520993483039060574521) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07ee0e9e1c1b6b7c
  have hBridge2 : q11EdgeS001G002082E2AtanP2 = N3.frac (86202541412241633789775906838936529256081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0d969e38ce623ade
  have hBridge3 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge10 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86202541412241633789775906838936529256081 : Int) * (293602693128386739241 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (25309298313145430053602972637080656208813520993483039060574521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E2AtanP2 * (q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (25309298313145430053602972637080656208813520993483039060574521) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25309298313145430053602972637080656208813520993483039060574521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (25309298313145430053602972637080656208813520993483039060574521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E2AtanP2 * (q11EdgeS001G002082E2AtanDown ^ 2)) = q11EdgeS001G002082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2AtanDown ^ 2) 2 q11EdgeS001G002082E2AtanP2 q11EdgeS001G002082E2AtanP3 q11EdgeS001G002082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_060836712d12fb38 : q11EdgeS001G002082E2AtanP4 = N3.frac (7430878145929233847283450609854921821614152434664764883794255689011251631275478561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanP4_exact : (q11EdgeS001G002082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G002082E2AtanP4 = N3.frac (7430878145929233847283450609854921821614152434664764883794255689011251631275478561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_060836712d12fb38
  have hBridge2 : q11EdgeS001G002082E2AtanP3 = N3.frac (25309298313145430053602972637080656208813520993483039060574521) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07ee0e9e1c1b6b7c
  have hBridge3 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge10 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25309298313145430053602972637080656208813520993483039060574521 : Int) * (293602693128386739241 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7430878145929233847283450609854921821614152434664764883794255689011251631275478561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E2AtanP3 * (q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (7430878145929233847283450609854921821614152434664764883794255689011251631275478561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7430878145929233847283450609854921821614152434664764883794255689011251631275478561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7430878145929233847283450609854921821614152434664764883794255689011251631275478561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E2AtanP3 * (q11EdgeS001G002082E2AtanDown ^ 2)) = q11EdgeS001G002082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2AtanDown ^ 2) 3 q11EdgeS001G002082E2AtanP3 q11EdgeS001G002082E2AtanP4 q11EdgeS001G002082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be11fefb487aa366 : q11EdgeS001G002082E2AtanP5 = N3.frac (2181725835953696259842233924975988975792527034482098428438355986610540758081891882672965519248592912201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanP5_exact : (q11EdgeS001G002082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G002082E2AtanP5 = N3.frac (2181725835953696259842233924975988975792527034482098428438355986610540758081891882672965519248592912201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_be11fefb487aa366
  have hBridge2 : q11EdgeS001G002082E2AtanP4 = N3.frac (7430878145929233847283450609854921821614152434664764883794255689011251631275478561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_060836712d12fb38
  have hBridge3 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge10 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7430878145929233847283450609854921821614152434664764883794255689011251631275478561 : Int) * (293602693128386739241 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2181725835953696259842233924975988975792527034482098428438355986610540758081891882672965519248592912201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E2AtanP4 * (q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (2181725835953696259842233924975988975792527034482098428438355986610540758081891882672965519248592912201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2181725835953696259842233924975988975792527034482098428438355986610540758081891882672965519248592912201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2181725835953696259842233924975988975792527034482098428438355986610540758081891882672965519248592912201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E2AtanP4 * (q11EdgeS001G002082E2AtanDown ^ 2)) = q11EdgeS001G002082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2AtanDown ^ 2) 4 q11EdgeS001G002082E2AtanP4 q11EdgeS001G002082E2AtanP5 q11EdgeS001G002082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0dd847213dd92a5 : q11EdgeS001G002082E2AtanP6 = N3.frac (640560581103786111189647579771392190355814000420413788573065288575937817654803755017485031212218805682879421767910594379441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanP6_exact : (q11EdgeS001G002082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G002082E2AtanP6 = N3.frac (640560581103786111189647579771392190355814000420413788573065288575937817654803755017485031212218805682879421767910594379441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d0dd847213dd92a5
  have hBridge2 : q11EdgeS001G002082E2AtanP5 = N3.frac (2181725835953696259842233924975988975792527034482098428438355986610540758081891882672965519248592912201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_be11fefb487aa366
  have hBridge3 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17134838579 : Int) * (-17134838579 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (293602693128386739241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082E2AtanDown ^ 2) = (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanDown) := pow_two q11EdgeS001G002082E2AtanDown
  have hBridge10 : (q11EdgeS001G002082E2AtanDown ^ 2) = N3.frac (293602693128386739241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2181725835953696259842233924975988975792527034482098428438355986610540758081891882672965519248592912201 : Int) * (293602693128386739241 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (640560581103786111189647579771392190355814000420413788573065288575937817654803755017485031212218805682879421767910594379441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082E2AtanP5 * (q11EdgeS001G002082E2AtanDown ^ 2)) = N3.frac (640560581103786111189647579771392190355814000420413788573065288575937817654803755017485031212218805682879421767910594379441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (640560581103786111189647579771392190355814000420413788573065288575937817654803755017485031212218805682879421767910594379441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (640560581103786111189647579771392190355814000420413788573065288575937817654803755017485031212218805682879421767910594379441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082E2AtanP5 * (q11EdgeS001G002082E2AtanDown ^ 2)) = q11EdgeS001G002082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082E2AtanDown ^ 2) 5 q11EdgeS001G002082E2AtanP5 q11EdgeS001G002082E2AtanP6 q11EdgeS001G002082E2AtanP5_exact hBridge19
def q11EdgeS001G002082E2AtanSeries : QI := ⟨((-143431007615507563820367020833339612799907295218265983534541174767852539735629900319418719854199453634567113365152360843561486946914527823320765033134811 : Rat) / (45045 * 2 ^ 494)), ((-143431007613412098935867751663891037611697563210110394261216562808671400424028342779643654086771948974950805332157270101427395823806120597010820421076261 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G002082E2AtanShifted : QI := ⟨((40147438610691600542178398611818232902630322292957070615809602092500851549770641744386259332387586389986123065332445056881411924684175126317146072254471480384517777941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((40147438610891439646745647711296466110563794551270303456580044052769487035579266670442800690073893565242252444499594292210898672145717537884501522965075097605894624747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS001G002082E2AtanPositive : QI := ⟨((304983913611975824653436346546055266991779180795949499845227930623610330005947492784293401485839669082557549769375656142817016797556348874789445274564010540671113308693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((304983913612175663759102182859978686684576590923137991875392478859944150065900264001336855890206728932488047808015422533153491077145733171734343335153313695483285788139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS001G002082E2AtanValue : QI := ⟨((190775340189 : Rat) / 137438953472), ((763101360757 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3e4f0be0e6f03763 : q11EdgeS001G002082E2AtanSeries.lo = N3.frac (-143431007615507563820367020833339612799907295218265983534541174767852539735629900319418719854199453634567113365152360843561486946914527823320765033134811) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_debddfcab65f364d : q11EdgeS001G002082E2AtanSeries.hi = N3.frac (-143431007613412098935867751663891037611697563210110394261216562808671400424028342779643654086771948974950805332157270101427395823806120597010820421076261) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanSeries_exact : atser q11EdgeS001G002082E2AtanRatio = q11EdgeS001G002082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082E2AtanRatio q11EdgeS001G002082E2AtanDown q11EdgeS001G002082E2AtanUp q11EdgeS001G002082E2AtanH0 q11EdgeS001G002082E2AtanP6 q11EdgeS001G002082E2AtanSeries
    q11EdgeS001G002082E2AtanDown_exact q11EdgeS001G002082E2AtanUp_exact q11EdgeS001G002082E2AtanH0_exact q11EdgeS001G002082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E2AtanDown = N3.frac (-17134838579) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G002082E2AtanUp = N3.frac (-68539354315) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082E2AtanH0 = N3.frac (8521970159772768149488972103972955728793856988005015812606899063167013391248675492209796126080207852766766549054431533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c85550f84badacac
  have hBridge7 : q11EdgeS001G002082E2AtanP6 = N3.frac (640560581103786111189647579771392190355814000420413788573065288575937817654803755017485031212218805682879421767910594379441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d0dd847213dd92a5
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-17134838579 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17134838578 rfl
  have hBridge11 : q11EdgeS001G002082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-17134838579 : Int) * (8521970159772768149488972103972955728793856988005015812606899063167013391248675492209796126080207852766766549054431533 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-146022583062761221561486078342210600994396041856277085191361728629113098976577425806568228622883893563926743353824569402562511607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanH0) = N3.frac (-146022583062761221561486078342210600994396041856277085191361728629113098976577425806568228622883893563926743353824569402562511607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G002082E2AtanDown) = N3.frac (17134838579) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17134838579) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17134838579 : Int) * (640560581103786111189647579771392190355814000420413788573065288575937817654803755017485031212218805682879421767910594379441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (10975902157283812660976756935280830903848113471352028403585308466976747289056598686147667332370145927804306755914006836795666211254339 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G002082E2AtanDown) * q11EdgeS001G002082E2AtanP6) = N3.frac (10975902157283812660976756935280830903848113471352028403585308466976747289056598686147667332370145927804306755914006836795666211254339) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (10975902157283812660976756935280830903848113471352028403585308466976747289056598686147667332370145927804306755914006836795666211254339 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (10975902157283812660976756935280830903848113471352028403585308466976747289056598686147667332370145927804306755914006836795666211254339 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G002082E2AtanDown) * q11EdgeS001G002082E2AtanP6) / (13 : Rat)) = N3.frac (10975902157283812660976756935280830903848113471352028403585308466976747289056598686147667332370145927804306755914006836795666211254339) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-146022583062761221561486078342210600994396041856277085191361728629113098976577425806568228622883893563926743353824569402562511607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (10975902157283812660976756935280830903848113471352028403585308466976747289056598686147667332370145927804306755914006836795666211254339 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-143431007615507563820367020833339612799907295218265983534541174767852539735629900319418719854199453634567113365152360843561486946914527823320765033134811 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanH0) - (((-q11EdgeS001G002082E2AtanDown) * q11EdgeS001G002082E2AtanP6) / (13 : Rat))) = N3.frac (-143431007615507563820367020833339612799907295218265983534541174767852539735629900319418719854199453634567113365152360843561486946914527823320765033134811) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-146022583062761221561486078342210600994396041856277085191361728629113098976577425806568228622883893563926743353824569402562511607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (10975902157283812660976756935280830903848113471352028403585308466976747289056598686147667332370145927804306755914006836795666211254339 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-143431007615507487757365070856517872230981733722107819867114818298295702889442224170560006691970558631232500040041081159715668462847148829353921040565541 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanH0) + (((-q11EdgeS001G002082E2AtanDown) * q11EdgeS001G002082E2AtanP6) / (13 : Rat))) = N3.frac (-143431007615507487757365070856517872230981733722107819867114818298295702889442224170560006691970558631232500040041081159715668462847148829353921040565541) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-68539354315 : Int) * 274877906944 - (-17134838579 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS001G002082E2AtanUp - q11EdgeS001G002082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-143431007615507487757365070856517872230981733722107819867114818298295702889442224170560006691970558631232500040041081159715668462847148829353921040565541 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-143431007613412098935867751663891037611697563210110394261216562808671400424028342779643654086771948974950805332157270101427395823806120597010820421076261 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanH0) + (((-q11EdgeS001G002082E2AtanDown) * q11EdgeS001G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G002082E2AtanUp - q11EdgeS001G002082E2AtanDown)) = N3.frac (-143431007613412098935867751663891037611697563210110394261216562808671400424028342779643654086771948974950805332157270101427395823806120597010820421076261) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G002082E2AtanSeries.lo = N3.frac (-143431007615507563820367020833339612799907295218265983534541174767852539735629900319418719854199453634567113365152360843561486946914527823320765033134811) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e4f0be0e6f03763
  have hBridge53 : q11EdgeS001G002082E2AtanSeries.hi = N3.frac (-143431007613412098935867751663891037611697563210110394261216562808671400424028342779643654086771948974950805332157270101427395823806120597010820421076261) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_debddfcab65f364d
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-143431007615507563820367020833339612799907295218265983534541174767852539735629900319418719854199453634567113365152360843561486946914527823320765033134811 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-143431007615507563820367020833339612799907295218265983534541174767852539735629900319418719854199453634567113365152360843561486946914527823320765033134811 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanH0) - (((-q11EdgeS001G002082E2AtanDown) * q11EdgeS001G002082E2AtanP6) / (13 : Rat))) = q11EdgeS001G002082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-143431007613412098935867751663891037611697563210110394261216562808671400424028342779643654086771948974950805332157270101427395823806120597010820421076261 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-143431007613412098935867751663891037611697563210110394261216562808671400424028342779643654086771948974950805332157270101427395823806120597010820421076261 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G002082E2AtanDown * q11EdgeS001G002082E2AtanH0) + (((-q11EdgeS001G002082E2AtanDown) * q11EdgeS001G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G002082E2AtanUp - q11EdgeS001G002082E2AtanDown)) = q11EdgeS001G002082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ec4dfae63f05c425 : q11EdgeS001G002082E2AtanShifted.lo = N3.frac (40147438610691600542178398611818232902630322292957070615809602092500851549770641744386259332387586389986123065332445056881411924684175126317146072254471480384517777941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf29c38c4dc5a251 : q11EdgeS001G002082E2AtanShifted.hi = N3.frac (40147438610891439646745647711296466110563794551270303456580044052769487035579266670442800690073893565242252444499594292210898672145717537884501522965075097605894624747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanShifted_exact : atanS q11EdgeS001G002082E2AtanReduced = q11EdgeS001G002082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082E2AtanReduced q11EdgeS001G002082E2AtanRatio q11EdgeS001G002082E2AtanIndex q11EdgeS001G002082E2AtanSeries q11EdgeS001G002082E2AtanShifted
    q11EdgeS001G002082E2AtanIndex_exact q11EdgeS001G002082E2AtanRatio_exact q11EdgeS001G002082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G002082E2AtanSeries.lo = N3.frac (-143431007615507563820367020833339612799907295218265983534541174767852539735629900319418719854199453634567113365152360843561486946914527823320765033134811) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e4f0be0e6f03763
  have hBridge9 : q11EdgeS001G002082E2AtanSeries.hi = N3.frac (-143431007613412098935867751663891037611697563210110394261216562808671400424028342779643654086771948974950805332157270101427395823806120597010820421076261) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_debddfcab65f364d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-143431007615507563820367020833339612799907295218265983534541174767852539735629900319418719854199453634567113365152360843561486946914527823320765033134811 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (40147438610691600542178398611818232902630322292957070615809602092500851549770641744386259332387586389986123065332445056881411924684175126317146072254471480384517777941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G002082E2AtanSeries.lo) = N3.frac (40147438610691600542178398611818232902630322292957070615809602092500851549770641744386259332387586389986123065332445056881411924684175126317146072254471480384517777941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-143431007613412098935867751663891037611697563210110394261216562808671400424028342779643654086771948974950805332157270101427395823806120597010820421076261 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (40147438610891439646745647711296466110563794551270303456580044052769487035579266670442800690073893565242252444499594292210898672145717537884501522965075097605894624747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G002082E2AtanSeries.hi) = N3.frac (40147438610891439646745647711296466110563794551270303456580044052769487035579266670442800690073893565242252444499594292210898672145717537884501522965075097605894624747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G002082E2AtanShifted.lo = N3.frac (40147438610691600542178398611818232902630322292957070615809602092500851549770641744386259332387586389986123065332445056881411924684175126317146072254471480384517777941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec4dfae63f05c425
  have hBridge21 : q11EdgeS001G002082E2AtanShifted.hi = N3.frac (40147438610891439646745647711296466110563794551270303456580044052769487035579266670442800690073893565242252444499594292210898672145717537884501522965075097605894624747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf29c38c4dc5a251
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (40147438610691600542178398611818232902630322292957070615809602092500851549770641744386259332387586389986123065332445056881411924684175126317146072254471480384517777941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (40147438610691600542178398611818232902630322292957070615809602092500851549770641744386259332387586389986123065332445056881411924684175126317146072254471480384517777941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G002082E2AtanSeries.lo) = q11EdgeS001G002082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (40147438610891439646745647711296466110563794551270303456580044052769487035579266670442800690073893565242252444499594292210898672145717537884501522965075097605894624747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (40147438610891439646745647711296466110563794551270303456580044052769487035579266670442800690073893565242252444499594292210898672145717537884501522965075097605894624747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G002082E2AtanSeries.hi) = q11EdgeS001G002082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G002082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5e8cf5b5915848f0 : q11EdgeS001G002082E2AtanPositive.lo = N3.frac (304983913611975824653436346546055266991779180795949499845227930623610330005947492784293401485839669082557549769375656142817016797556348874789445274564010540671113308693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a983005ea5017ea9 : q11EdgeS001G002082E2AtanPositive.hi = N3.frac (304983913612175663759102182859978686684576590923137991875392478859944150065900264001336855890206728932488047808015422533153491077145733171734343335153313695483285788139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082E2AtanPositive_exact : atanP q11EdgeS001G002082E2AtanMagnitude = q11EdgeS001G002082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082E2AtanMagnitude q11EdgeS001G002082E2AtanReduced q11EdgeS001G002082E2AtanShifted q11EdgeS001G002082E2AtanPositive
    q11EdgeS001G002082E2AtanReduced_exact q11EdgeS001G002082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E2AtanMagnitude = N3.frac (505142052173953038209) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (505142052173953038209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411799814448953038208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082E2AtanShifted.lo = N3.frac (40147438610691600542178398611818232902630322292957070615809602092500851549770641744386259332387586389986123065332445056881411924684175126317146072254471480384517777941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec4dfae63f05c425
  have hBridge24 : q11EdgeS001G002082E2AtanShifted.hi = N3.frac (40147438610891439646745647711296466110563794551270303456580044052769487035579266670442800690073893565242252444499594292210898672145717537884501522965075097605894624747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf29c38c4dc5a251
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (40147438610891439646745647711296466110563794551270303456580044052769487035579266670442800690073893565242252444499594292210898672145717537884501522965075097605894624747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304983913611975824653436346546055266991779180795949499845227930623610330005947492784293401485839669082557549769375656142817016797556348874789445274564010540671113308693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082E2AtanShifted.hi) = N3.frac (304983913611975824653436346546055266991779180795949499845227930623610330005947492784293401485839669082557549769375656142817016797556348874789445274564010540671113308693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (40147438610691600542178398611818232902630322292957070615809602092500851549770641744386259332387586389986123065332445056881411924684175126317146072254471480384517777941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304983913612175663759102182859978686684576590923137991875392478859944150065900264001336855890206728932488047808015422533153491077145733171734343335153313695483285788139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082E2AtanShifted.lo) = N3.frac (304983913612175663759102182859978686684576590923137991875392478859944150065900264001336855890206728932488047808015422533153491077145733171734343335153313695483285788139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082E2AtanPositive.lo = N3.frac (304983913611975824653436346546055266991779180795949499845227930623610330005947492784293401485839669082557549769375656142817016797556348874789445274564010540671113308693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e8cf5b5915848f0
  have hBridge46 : q11EdgeS001G002082E2AtanPositive.hi = N3.frac (304983913612175663759102182859978686684576590923137991875392478859944150065900264001336855890206728932488047808015422533153491077145733171734343335153313695483285788139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a983005ea5017ea9
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (304983913611975824653436346546055266991779180795949499845227930623610330005947492784293401485839669082557549769375656142817016797556348874789445274564010540671113308693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304983913611975824653436346546055266991779180795949499845227930623610330005947492784293401485839669082557549769375656142817016797556348874789445274564010540671113308693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082E2AtanShifted.hi) = q11EdgeS001G002082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (304983913612175663759102182859978686684576590923137991875392478859944150065900264001336855890206728932488047808015422533153491077145733171734343335153313695483285788139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304983913612175663759102182859978686684576590923137991875392478859944150065900264001336855890206728932488047808015422533153491077145733171734343335153313695483285788139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082E2AtanShifted.lo) = q11EdgeS001G002082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082E2AtanValue_exact : atanI q11EdgeS001G002082E2AtanArgument = q11EdgeS001G002082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082E2AtanArgument q11EdgeS001G002082E2AtanMagnitude q11EdgeS001G002082E2AtanPositive q11EdgeS001G002082E2AtanValue
    q11EdgeS001G002082E2AtanMagnitude_exact q11EdgeS001G002082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E2AtanArgument = N3.frac (505142052173953038209) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (505142052173953038209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505142052173953038209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082E2AtanPositive.lo = N3.frac (304983913611975824653436346546055266991779180795949499845227930623610330005947492784293401485839669082557549769375656142817016797556348874789445274564010540671113308693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e8cf5b5915848f0
  have hBridge10 : q11EdgeS001G002082E2AtanPositive.hi = N3.frac (304983913612175663759102182859978686684576590923137991875392478859944150065900264001336855890206728932488047808015422533153491077145733171734343335153313695483285788139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a983005ea5017ea9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1526202721512 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (304983913611975824653436346546055266991779180795949499845227930623610330005947492784293401485839669082557549769375656142817016797556348874789445274564010540671113308693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92348142719194362316067302255000914573377128040258568088319078795017489125531018169975444531406294091396726730653908470609716321440515785591007944117645503177601056768 rfl
  have hInt13 : (304983913611975824653436346546055266991779180795949499845227930623610330005947492784293401485839669082557549769375656142817016797556348874789445274564010540671113308693 : Int) * 1099511627776 < ((1526202721512 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 127369300169842934656720271520050923305444127172778346740510179402365120210619516764898287363117136910000779694914468604898805654299391732568118583882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS001G002082E2AtanPositive.lo) = N3.frac (1526202721512) 1099511627776 := root129_rdn_cert (1526202721512 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1526202721514 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (304983913612175663759102182859978686684576590923137991875392478859944150065900264001336855890206728932488047808015422533153491077145733171734343335153313695483285788139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92356120194100815177590647916043348636641939288246977718558261236588270322949629506764211229179042021184109028318162891182055569198818644362066977181535917718963748863 rfl
  have hInt17 : (304983913612175663759102182859978686684576590923137991875392478859944150065900264001336855890206728932488047808015422533153491077145733171734343335153313695483285788139 : Int) * 1099511627776 ≤ (1526202721514 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127361322694936481795196925859008489242179315924789937110270996960794339013200905428109520665344388980213397397250214184326466406541088873797059550818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS001G002082E2AtanPositive.hi) = N3.frac (1526202721514) 1099511627776 := root129_rup_cert (1526202721514 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082E2AtanValue.lo = N3.frac (190775340189) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G002082E2AtanValue.hi = N3.frac (763101360757) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1526202721512 : Int) * 137438953472 = (190775340189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082E2AtanPositive.lo) = q11EdgeS001G002082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1526202721514 : Int) * 549755813888 = (763101360757 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082E2AtanPositive.hi) = q11EdgeS001G002082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082E2 : EV := ⟨⟨((-90648668911 : Rat) / 137438953472), ((-362594675377 : Rat) / 549755813888)⟩, ⟨((-978932941365 : Rat) / 1099511627776), ((-1957865880091 : Rat) / 2199023255552)⟩, ⟨((190775340189 : Rat) / 137438953472), ((763101360757 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G002082E2AtU_exact : edge q11EdgeS001G002082E2U q11EdgeS001G002082Y = q11EdgeS001G002082E2 := by
  refine q11Edge082_exact q11EdgeS001G002082E2U q11EdgeS001G002082Y q11EdgeS001G002082E2LogArgument q11EdgeS001G002082E2AtanArgument q11EdgeS001G002082E2LogValue q11EdgeS001G002082E2AtanValue q11EdgeS001G002082E2
    q11EdgeS001G002082E2LogArgument_exact q11EdgeS001G002082E2AtanArgument_exact q11EdgeS001G002082E2LogValue_exact q11EdgeS001G002082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082E2U = N3.frac (505142052173953038209) (1251329154416355205000) := rfl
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
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (505142052173953038209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505142052173953038209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082E2LogValue.lo = N3.frac (-978932941365) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G002082E2LogValue.hi = N3.frac (-1957865880091) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-978932941365 : Int) * (1099511627776 : Int) = (-978932941365 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.lo) = N3.frac (-978932941365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1957865880091 : Int) * (2199023255552 : Int) = (-1957865880091 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.hi) = N3.frac (-1957865880091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082E2AtanValue.lo = N3.frac (190775340189) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G002082E2AtanValue.hi = N3.frac (763101360757) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-978932941365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2078444569141 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2078444569141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (505142052173953038209 : Int) * (-2078444569141 : Int) * (1375850955455892370686560174080000 : Int) = (-1049909754985692364883072915308469 : Int) * 1251329154416355205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1049909754985692364883072915308469) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537441779474957957299437568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (190775340189 : Int) * (537441779474957957299437568 : Int) = (55648116112466826343828125 : Int) * 250265830883271041 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082E2AtanValue.lo) = N3.frac (55648116112466826343828125) (537441779474957957299437568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537441779474957957299437568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1049909754985692364883072915308469 : Int) * 537441779474957957299437568 + (55648116112466826343828125 : Int) * 1375850955455892370686560174080000) * (1375850955455892370686560174080000 : Int) = (-907450577737777289442872915308469 : Int) * 1375850955455892370686560174080000 * 537441779474957957299437568 := rfl
  have hBridge57 : ((q11EdgeS001G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E2AtanValue.lo)) = N3.frac (-907450577737777289442872915308469) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1957865880091 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4156889135643 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4156889135643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (505142052173953038209 : Int) * (-4156889135643 : Int) * (2751701910911784741373120348160000 : Int) = (-2099819508638314854079083762783387 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2099819508638314854079083762783387) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (763101360757 : Int) * (2149767117899831829197750272 : Int) = (222592464450158999868203125 : Int) * 250265830883271041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082E2AtanValue.hi) = N3.frac (222592464450158999868203125) (2149767117899831829197750272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149767117899831829197750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2099819508638314854079083762783387 : Int) * 2149767117899831829197750272 + (222592464450158999868203125 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (-1814901154142111334247783762783387 : Int) * 2751701910911784741373120348160000 * 2149767117899831829197750272 := rfl
  have hBridge77 : ((q11EdgeS001G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E2AtanValue.hi)) = N3.frac (-1814901154142111334247783762783387) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375850955455892370686560174080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-725189351288 : Int) * 1375850955455892370686560174080000 ≤ (-907450577737777289442872915308469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1298437391836700548534212866605056 rfl
  have hInt80 : (-907450577737777289442872915308469 : Int) * 1099511627776 < ((-725189351288 : Int)+1) * 1375850955455892370686560174080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77413563619191822152347307474943 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E2AtanValue.lo))) = N3.frac (-725189351288) 1099511627776 := root129_rdn_cert (-725189351288 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-725189350754 : Int)-1) * 2751701910911784741373120348160000 < (-1814901154142111334247783762783387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076108726488790952205870000242687 rfl
  have hInt84 : (-1814901154142111334247783762783387 : Int) * 1099511627776 ≤ (-725189350754 : Int) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 675593184422993789167250347917312 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E2AtanValue.hi))) = N3.frac (-725189350754) 1099511627776 := root129_rup_cert (-725189350754 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082E2.g.lo = N3.frac (-90648668911) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-725189351288 : Int) * 137438953472 = (-90648668911 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E2AtanValue.lo))) = q11EdgeS001G002082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082E2.g.hi = N3.frac (-362594675377) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-725189350754 : Int) * 549755813888 = (-362594675377 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082E2AtanValue.hi))) = q11EdgeS001G002082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082E2.l.lo = N3.frac (-978932941365) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-978932941365 : Int) * 1099511627776 = (-978932941365 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.lo) = q11EdgeS001G002082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082E2.l.hi = N3.frac (-1957865880091) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1957865880091 : Int) * 2199023255552 = (-1957865880091 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082E2LogValue.hi) = q11EdgeS001G002082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082E2.a.lo = N3.frac (190775340189) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (190775340189 : Int) * 137438953472 = (190775340189 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G002082E2AtanValue.lo = q11EdgeS001G002082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082E2.a.hi = N3.frac (763101360757) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (763101360757 : Int) * 549755813888 = (763101360757 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G002082E2AtanValue.hi = q11EdgeS001G002082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082E2_exact : edge (q11EdgeS001G002082X - 2) q11EdgeS001G002082Y = q11EdgeS001G002082E2 := by
  rw [q11EdgeS001G002082E2U_exact]
  exact q11EdgeS001G002082E2AtU_exact

end Li2Lean.P0.Q11Data
end
