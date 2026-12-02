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
def q11EdgeS001G002082F04U : Rat := ((8638781555880261870709 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082F04LogArgument : Rat := ((74637259543560508463451893906014108232162681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082F04AtanArgument : Rat := ((8638781555880261870709 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082F04U_exact : q11EdgeS001G002082X + frequencyEdge 4 = q11EdgeS001G002082F04U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 2 + (9 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (8638781555880261870709 : Int) * 1251329154416355205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G002082X + frequencyEdge 4) = N3.frac (8638781555880261870709) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082F04U = N3.frac (8638781555880261870709) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8638781555880261870709 : Int) * 1251329154416355205000 = (8638781555880261870709 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X + frequencyEdge 4) = q11EdgeS001G002082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082F04LogArgument_exact : q11EdgeS001G002082F04U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082F04LogArgument := by
  have hBridge1 : q11EdgeS001G002082F04U = N3.frac (8638781555880261870709) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8638781555880261870709 : Int) * (8638781555880261870709 : Int) * (1565824652692350529045644796730592025000000 : Int) = (74628546770216998050276268906014108232162681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082F04U * q11EdgeS001G002082F04U) = N3.frac (74628546770216998050276268906014108232162681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04U ^ 2) = (q11EdgeS001G002082F04U * q11EdgeS001G002082F04U) := pow_two q11EdgeS001G002082F04U
  have hBridge8 : (q11EdgeS001G002082F04U ^ 2) = N3.frac (74628546770216998050276268906014108232162681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74628546770216998050276268906014108232162681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (74637259543560508463451893906014108232162681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082F04U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (74637259543560508463451893906014108232162681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082F04LogArgument = N3.frac (74637259543560508463451893906014108232162681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74637259543560508463451893906014108232162681 : Int) * 1565824652692350529045644796730592025000000 = (74637259543560508463451893906014108232162681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082F04U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082F04AtanArgument_exact : q11EdgeS001G002082F04U / q11EdgeS001G002082Y = q11EdgeS001G002082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G002082F04U = N3.frac (8638781555880261870709) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8638781555880261870709 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (8638781555880261870709 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082F04U / q11EdgeS001G002082Y) = N3.frac (8638781555880261870709) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082F04AtanArgument = N3.frac (8638781555880261870709) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8638781555880261870709 : Int) * 93342237725000000000 = (8638781555880261870709 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082F04U / q11EdgeS001G002082Y) = q11EdgeS001G002082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082F04LogK : Int := 6
def q11EdgeS001G002082F04LogDown : Rat := ((409451451989 : Rat) / 549755813888)
def q11EdgeS001G002082F04LogUp : Rat := ((818902903979 : Rat) / 1099511627776)
def q11EdgeS001G002082F04LogY : Rat := ((-140304361899 : Rat) / 959207265877)
theorem q11EdgeS001G002082F04LogK_exact : logRed q11EdgeS001G002082F04LogArgument = q11EdgeS001G002082F04LogK := by
  have hBridge1 : q11EdgeS001G002082F04LogArgument = N3.frac (74637259543560508463451893906014108232162681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-250678470583255480936013971697118401252279 : Int) * 74637259543560508463451893906014108232162681 + (11948945904469243409490389957194638383867474 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082F04LogArgument.num = (74637259543560508463451893906014108232162681 : Int) ∧ q11EdgeS001G002082F04LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (-250678470583255480936013971697118401252279) (11948945904469243409490389957194638383867474) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74637259543560508463451893906014108232162681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74637259543560508463451893906014108232162681 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74637259543560508463451893906014108232162681 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565824652692350529045644796730592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565824652692350529045644796730592025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565824652692350529045644796730592025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50106388886155216929460633495378944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74637259543560508463451893906014108232162681 : Int) * 1 * (50106388886155216929460633495378944800000000 : Int) = (74637259543560508463451893906014108232162681 : Int) * 1565824652692350529045644796730592025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082F04LogArgument / pow2z (5 : Int)) = N3.frac (74637259543560508463451893906014108232162681) (50106388886155216929460633495378944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50106388886155216929460633495378944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50106388886155216929460633495378944799999999 rfl
  have hInt41 : (4 : Int) * 50106388886155216929460633495378944800000000 < (74637259543560508463451893906014108232162681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23486223086060657672513147736526545496488042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G002082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G002082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74637259543560508463451893906014108232162681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G002082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G002082F04LogDown_exact : rdn (q11EdgeS001G002082F04LogArgument / pow2z q11EdgeS001G002082F04LogK) = q11EdgeS001G002082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G002082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F04LogArgument = N3.frac (74637259543560508463451893906014108232162681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100212777772310433858921266990757889600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74637259543560508463451893906014108232162681 : Int) * 1 * (100212777772310433858921266990757889600000000 : Int) = (74637259543560508463451893906014108232162681 : Int) * 1565824652692350529045644796730592025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F04LogArgument / pow2z q11EdgeS001G002082F04LogK) = N3.frac (74637259543560508463451893906014108232162681) (100212777772310433858921266990757889600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100212777772310433858921266990757889600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818902903978 : Int) * 100212777772310433858921266990757889600000000 ≤ (74637259543560508463451893906014108232162681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33021473820494171276917817811506274350227456 rfl
  have hInt18 : (74637259543560508463451893906014108232162681 : Int) * 1099511627776 < ((818902903978 : Int)+1) * 100212777772310433858921266990757889600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67191303951816262582003449179251615249772543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082F04LogArgument / pow2z q11EdgeS001G002082F04LogK)) = N3.frac (818902903978) 1099511627776 := root129_rdn_cert (818902903978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082F04LogDown = N3.frac (409451451989) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818902903978 : Int) * 549755813888 = (409451451989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082F04LogArgument / pow2z q11EdgeS001G002082F04LogK)) = q11EdgeS001G002082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082F04LogUp_exact : rup (q11EdgeS001G002082F04LogArgument / pow2z q11EdgeS001G002082F04LogK) = q11EdgeS001G002082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G002082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F04LogArgument = N3.frac (74637259543560508463451893906014108232162681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100212777772310433858921266990757889600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74637259543560508463451893906014108232162681 : Int) * 1 * (100212777772310433858921266990757889600000000 : Int) = (74637259543560508463451893906014108232162681 : Int) * 1565824652692350529045644796730592025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F04LogArgument / pow2z q11EdgeS001G002082F04LogK) = N3.frac (74637259543560508463451893906014108232162681) (100212777772310433858921266990757889600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100212777772310433858921266990757889600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818902903979 : Int)-1) * 100212777772310433858921266990757889600000000 < (74637259543560508463451893906014108232162681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33021473820494171276917817811506274350227455 rfl
  have hInt18 : (74637259543560508463451893906014108232162681 : Int) * 1099511627776 ≤ (818902903979 : Int) * 100212777772310433858921266990757889600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67191303951816262582003449179251615249772544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082F04LogArgument / pow2z q11EdgeS001G002082F04LogK)) = N3.frac (818902903979) 1099511627776 := root129_rup_cert (818902903979 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082F04LogUp = N3.frac (818902903979) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818902903979 : Int) * 1099511627776 = (818902903979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082F04LogArgument / pow2z q11EdgeS001G002082F04LogK)) = q11EdgeS001G002082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082F04LogY_exact : logCoordinate q11EdgeS001G002082F04LogDown = q11EdgeS001G002082F04LogY := by
  have hBridge1 : q11EdgeS001G002082F04LogDown = N3.frac (409451451989) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409451451989 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140304361899 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082F04LogDown - (1 : Rat)) = N3.frac (-140304361899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409451451989 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959207265877 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082F04LogDown + (1 : Rat)) = N3.frac (959207265877) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140304361899 : Int) * 549755813888 * (959207265877 : Int) = (-140304361899 : Int) * 549755813888 * (959207265877 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082F04LogDown - (1 : Rat)) / (q11EdgeS001G002082F04LogDown + (1 : Rat))) = N3.frac (-140304361899) (959207265877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082F04LogDown = ((q11EdgeS001G002082F04LogDown - (1 : Rat)) / (q11EdgeS001G002082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082F04LogDown = N3.frac (-140304361899) (959207265877) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt23 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140304361899 : Int) * 959207265877 = (-140304361899 : Int) * 959207265877 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082F04LogDown = q11EdgeS001G002082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082F04LogH0 : Rat := ((36526971520638365862271345075514983115918348973378925871340593236551162112468936771643773364906649241682689063284658919284 : Rat) / 36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695)
def q11EdgeS001G002082F04LogH1 : Rat := ((39928916734593457172209932492123835790002092804234868845142283791330164120669802911512724047325367 : Rat) / 118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365)
def q11EdgeS001G002082F04LogH2 : Rat := ((8700915320780253267682355268113548379538859115597482630965675601016537504 : Rat) / 42838814953764545420891690861776510041690421380118895177742607812121002895)
def q11EdgeS001G002082F04LogH3 : Rat := ((1352808801978649154336096016555661835217671280385 : Rat) / 9311990505084388706655926600160866922554878385051)
def q11EdgeS001G002082F04LogH4 : Rat := ((10298032193734497520346228 : Rat) / 91087779312211747089333771)
def q11EdgeS001G002082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082F04LogP1 : Rat := ((19685313967885562886201 : Rat) / 920078578911229768579129)
def q11EdgeS001G002082F04LogP2 : Rat := ((387511586014230443994562975364150645276212401 : Rat) / 846544591371308064241447872741896992959534398641)
def q11EdgeS001G002082F04LogP3 : Rat := ((7628287236883418298469870788838738484563017854681663967679067978601 : Rat) / 778887544613900825834394379305027455303462206911252639595320142038563689)
def q11EdgeS001G002082F04LogP4 : Rat := ((150165229295264319843837053456764281638632363135980815017411982995987823038590580466184801 : Rat) / 716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881)
def q11EdgeS001G002082F04LogP5 : Rat := ((2956049685736805036240390035586651082629211006033372763307367743041869237554901245218730150569222111456598831001 : Rat) / 659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649)
def q11EdgeS001G002082F04LogP6 : Rat := ((58190766168398456757313535228207001797600554332219939559666259754908350976843383469005114249913748554664075318280790859895248193917201 : Rat) / 606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721)
theorem q11EdgeS001G002082F04LogH6_exact : hsum (q11EdgeS001G002082F04LogY ^ 2) 6 0 = q11EdgeS001G002082F04LogH6 := by
  have hBridge1 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt2 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge6 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge8 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082F04LogH5_exact : hsum (q11EdgeS001G002082F04LogY ^ 2) 5 1 = q11EdgeS001G002082F04LogH5 := by
  have hBridge1 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt2 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge6 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge8 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19685313967885562886201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920078578911229768579129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH6)) = q11EdgeS001G002082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 5 0 q11EdgeS001G002082F04LogH6 q11EdgeS001G002082F04LogH5 q11EdgeS001G002082F04LogH6_exact hBridge32
theorem q11EdgeS001G002082F04LogH4_exact : hsum (q11EdgeS001G002082F04LogY ^ 2) 4 2 = q11EdgeS001G002082F04LogH4 := by
  have hBridge1 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt2 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge6 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge8 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F04LogH4 = N3.frac (10298032193734497520346228) (91087779312211747089333771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10120864368023527454370419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19685313967885562886201 : Int) * (1 : Int) * (10120864368023527454370419 : Int) = (19685313967885562886201 : Int) * 920078578911229768579129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH5) = N3.frac (19685313967885562886201) (10120864368023527454370419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10120864368023527454370419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91087779312211747089333771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10120864368023527454370419 + (19685313967885562886201 : Int) * 9) * (91087779312211747089333771 : Int) = (10298032193734497520346228 : Int) * 9 * 10120864368023527454370419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH5)) = N3.frac (10298032193734497520346228) (91087779312211747089333771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91087779312211747089333771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91087779312211747089333771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10298032193734497520346228 : Int) * 91087779312211747089333771 = (10298032193734497520346228 : Int) * 91087779312211747089333771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH5)) = q11EdgeS001G002082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 4 1 q11EdgeS001G002082F04LogH5 q11EdgeS001G002082F04LogH4 q11EdgeS001G002082F04LogH5_exact hBridge32
theorem q11EdgeS001G002082F04LogH3_exact : hsum (q11EdgeS001G002082F04LogY ^ 2) 3 3 = q11EdgeS001G002082F04LogH3 := by
  have hBridge1 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt2 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge6 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge8 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F04LogH3 = N3.frac (1352808801978649154336096016555661835217671280385) (9311990505084388706655926600160866922554878385051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F04LogH4 = N3.frac (10298032193734497520346228) (91087779312211747089333771) := rfl
  have hInt19 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91087779312211747089333771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9311990505084388706655926600160866922554878385051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19685313967885562886201 : Int) * (10298032193734497520346228 : Int) * (9311990505084388706655926600160866922554878385051 : Int) = (22524444109450767670963645104109417709831511092 : Int) * 920078578911229768579129 * 91087779312211747089333771 := rfl
  have hBridge23 : ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH4) = N3.frac (22524444109450767670963645104109417709831511092) (9311990505084388706655926600160866922554878385051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9311990505084388706655926600160866922554878385051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9311990505084388706655926600160866922554878385051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9311990505084388706655926600160866922554878385051 + (22524444109450767670963645104109417709831511092 : Int) * 7) * (9311990505084388706655926600160866922554878385051 : Int) = (1352808801978649154336096016555661835217671280385 : Int) * 7 * 9311990505084388706655926600160866922554878385051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH4)) = N3.frac (1352808801978649154336096016555661835217671280385) (9311990505084388706655926600160866922554878385051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9311990505084388706655926600160866922554878385051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9311990505084388706655926600160866922554878385051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1352808801978649154336096016555661835217671280385 : Int) * 9311990505084388706655926600160866922554878385051 = (1352808801978649154336096016555661835217671280385 : Int) * 9311990505084388706655926600160866922554878385051 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH4)) = q11EdgeS001G002082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 3 2 q11EdgeS001G002082F04LogH4 q11EdgeS001G002082F04LogH3 q11EdgeS001G002082F04LogH4_exact hBridge32
theorem q11EdgeS001G002082F04LogH2_exact : hsum (q11EdgeS001G002082F04LogY ^ 2) 2 4 = q11EdgeS001G002082F04LogH2 := by
  have hBridge1 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt2 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge6 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge8 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F04LogH2 = N3.frac (8700915320780253267682355268113548379538859115597482630965675601016537504) (42838814953764545420891690861776510041690421380118895177742607812121002895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F04LogH3 = N3.frac (1352808801978649154336096016555661835217671280385) (9311990505084388706655926600160866922554878385051) := rfl
  have hInt19 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9311990505084388706655926600160866922554878385051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8567762990752909084178338172355302008338084276023779035548521562424200579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19685313967885562886201 : Int) * (1352808801978649154336096016555661835217671280385 : Int) * (8567762990752909084178338172355302008338084276023779035548521562424200579 : Int) = (26630466005468836700803419151649274240154967914740719083430807718467385 : Int) * 920078578911229768579129 * 9311990505084388706655926600160866922554878385051 := rfl
  have hBridge23 : ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH3) = N3.frac (26630466005468836700803419151649274240154967914740719083430807718467385) (8567762990752909084178338172355302008338084276023779035548521562424200579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8567762990752909084178338172355302008338084276023779035548521562424200579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42838814953764545420891690861776510041690421380118895177742607812121002895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8567762990752909084178338172355302008338084276023779035548521562424200579 + (26630466005468836700803419151649274240154967914740719083430807718467385 : Int) * 5) * (42838814953764545420891690861776510041690421380118895177742607812121002895 : Int) = (8700915320780253267682355268113548379538859115597482630965675601016537504 : Int) * 5 * 8567762990752909084178338172355302008338084276023779035548521562424200579 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH3)) = N3.frac (8700915320780253267682355268113548379538859115597482630965675601016537504) (42838814953764545420891690861776510041690421380118895177742607812121002895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42838814953764545420891690861776510041690421380118895177742607812121002895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42838814953764545420891690861776510041690421380118895177742607812121002895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8700915320780253267682355268113548379538859115597482630965675601016537504 : Int) * 42838814953764545420891690861776510041690421380118895177742607812121002895 = (8700915320780253267682355268113548379538859115597482630965675601016537504 : Int) * 42838814953764545420891690861776510041690421380118895177742607812121002895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH3)) = q11EdgeS001G002082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 2 3 q11EdgeS001G002082F04LogH3 q11EdgeS001G002082F04LogH2 q11EdgeS001G002082F04LogH3_exact hBridge32
theorem q11EdgeS001G002082F04LogH1_exact : hsum (q11EdgeS001G002082F04LogY ^ 2) 1 5 = q11EdgeS001G002082F04LogH1 := by
  have hBridge1 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt2 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge6 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge8 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F04LogH1 = N3.frac (39928916734593457172209932492123835790002092804234868845142283791330164120669802911512724047325367) (118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F04LogH2 = N3.frac (8700915320780253267682355268113548379538859115597482630965675601016537504) (42838814953764545420891690861776510041690421380118895177742607812121002895) := rfl
  have hInt19 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42838814953764545420891690861776510041690421380118895177742607812121002895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39415075984900822134193435935982231155121156969869592032030588554465574433310391085564002645578455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19685313967885562886201 : Int) * (8700915320780253267682355268113548379538859115597482630965675601016537504 : Int) * (39415075984900822134193435935982231155121156969869592032030588554465574433310391085564002645578455 : Int) = (171280249897545012672165518713868211626978611455092271037231745621529895786470608649573800582304 : Int) * 920078578911229768579129 * 42838814953764545420891690861776510041690421380118895177742607812121002895 := rfl
  have hBridge23 : ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH2) = N3.frac (171280249897545012672165518713868211626978611455092271037231745621529895786470608649573800582304) (39415075984900822134193435935982231155121156969869592032030588554465574433310391085564002645578455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39415075984900822134193435935982231155121156969869592032030588554465574433310391085564002645578455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39415075984900822134193435935982231155121156969869592032030588554465574433310391085564002645578455 + (171280249897545012672165518713868211626978611455092271037231745621529895786470608649573800582304 : Int) * 3) * (118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365 : Int) = (39928916734593457172209932492123835790002092804234868845142283791330164120669802911512724047325367 : Int) * 3 * 39415075984900822134193435935982231155121156969869592032030588554465574433310391085564002645578455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH2)) = N3.frac (39928916734593457172209932492123835790002092804234868845142283791330164120669802911512724047325367) (118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39928916734593457172209932492123835790002092804234868845142283791330164120669802911512724047325367 : Int) * 118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365 = (39928916734593457172209932492123835790002092804234868845142283791330164120669802911512724047325367 : Int) * 118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH2)) = q11EdgeS001G002082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 1 4 q11EdgeS001G002082F04LogH2 q11EdgeS001G002082F04LogH1 q11EdgeS001G002082F04LogH2_exact hBridge32
theorem q11EdgeS001G002082F04LogH0_exact : hsum (q11EdgeS001G002082F04LogY ^ 2) 0 6 = q11EdgeS001G002082F04LogH0 := by
  have hBridge1 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt2 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge6 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge8 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082F04LogH0 = N3.frac (36526971520638365862271345075514983115918348973378925871340593236551162112468936771643773364906649241682689063284658919284) (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082F04LogH1 = N3.frac (39928916734593457172209932492123835790002092804234868845142283791330164120669802911512724047325367) (118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365) := rfl
  have hInt19 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19685313967885562886201 : Int) * (39928916734593457172209932492123835790002092804234868845142283791330164120669802911512724047325367 : Int) * (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 : Int) = (262004420772677393761762166192375124625915743053645364889747014449912096608592835202916685898218618972261999705013853589 : Int) * 920078578911229768579129 * 118245227954702466402580307807946693465363470909608776096091765663396723299931173256692007936735365 := rfl
  have hBridge23 : ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH1) = N3.frac (262004420772677393761762166192375124625915743053645364889747014449912096608592835202916685898218618972261999705013853589) (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 + (262004420772677393761762166192375124625915743053645364889747014449912096608592835202916685898218618972261999705013853589 : Int) * 1) * (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 : Int) = (36526971520638365862271345075514983115918348973378925871340593236551162112468936771643773364906649241682689063284658919284 : Int) * 1 * 36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH1)) = N3.frac (36526971520638365862271345075514983115918348973378925871340593236551162112468936771643773364906649241682689063284658919284) (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36526971520638365862271345075514983115918348973378925871340593236551162112468936771643773364906649241682689063284658919284 : Int) * 36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 = (36526971520638365862271345075514983115918348973378925871340593236551162112468936771643773364906649241682689063284658919284 : Int) * 36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082F04LogY ^ 2) * q11EdgeS001G002082F04LogH1)) = q11EdgeS001G002082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 0 5 q11EdgeS001G002082F04LogH1 q11EdgeS001G002082F04LogH0 q11EdgeS001G002082F04LogH1_exact hBridge32
theorem q11EdgeS001G002082F04LogP0_exact : (q11EdgeS001G002082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082F04LogP0 := by
  have hBridge1 : q11EdgeS001G002082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082F04LogP1_exact : (q11EdgeS001G002082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082F04LogP1 := by
  have hBridge1 : q11EdgeS001G002082F04LogP1 = N3.frac (19685313967885562886201) (920078578911229768579129) := rfl
  have hBridge2 : q11EdgeS001G002082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt4 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge8 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge10 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19685313967885562886201 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 1 * 920078578911229768579129 := rfl
  have hBridge15 : (q11EdgeS001G002082F04LogP0 * (q11EdgeS001G002082F04LogY ^ 2)) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19685313967885562886201 : Int) * 920078578911229768579129 = (19685313967885562886201 : Int) * 920078578911229768579129 := rfl
  have hBridge19 : (q11EdgeS001G002082F04LogP0 * (q11EdgeS001G002082F04LogY ^ 2)) = q11EdgeS001G002082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 0 q11EdgeS001G002082F04LogP0 q11EdgeS001G002082F04LogP1 q11EdgeS001G002082F04LogP0_exact hBridge19
theorem q11EdgeS001G002082F04LogP2_exact : (q11EdgeS001G002082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082F04LogP2 := by
  have hBridge1 : q11EdgeS001G002082F04LogP2 = N3.frac (387511586014230443994562975364150645276212401) (846544591371308064241447872741896992959534398641) := rfl
  have hBridge2 : q11EdgeS001G002082F04LogP1 = N3.frac (19685313967885562886201) (920078578911229768579129) := rfl
  have hBridge3 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt4 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge8 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge10 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge9.trans hBridge8
  have hInt11 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846544591371308064241447872741896992959534398641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19685313967885562886201 : Int) * (19685313967885562886201 : Int) * (846544591371308064241447872741896992959534398641 : Int) = (387511586014230443994562975364150645276212401 : Int) * 920078578911229768579129 * 920078578911229768579129 := rfl
  have hBridge15 : (q11EdgeS001G002082F04LogP1 * (q11EdgeS001G002082F04LogY ^ 2)) = N3.frac (387511586014230443994562975364150645276212401) (846544591371308064241447872741896992959534398641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846544591371308064241447872741896992959534398641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846544591371308064241447872741896992959534398641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (387511586014230443994562975364150645276212401 : Int) * 846544591371308064241447872741896992959534398641 = (387511586014230443994562975364150645276212401 : Int) * 846544591371308064241447872741896992959534398641 := rfl
  have hBridge19 : (q11EdgeS001G002082F04LogP1 * (q11EdgeS001G002082F04LogY ^ 2)) = q11EdgeS001G002082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 1 q11EdgeS001G002082F04LogP1 q11EdgeS001G002082F04LogP2 q11EdgeS001G002082F04LogP1_exact hBridge19
theorem q11EdgeS001G002082F04LogP3_exact : (q11EdgeS001G002082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082F04LogP3 := by
  have hBridge1 : q11EdgeS001G002082F04LogP3 = N3.frac (7628287236883418298469870788838738484563017854681663967679067978601) (778887544613900825834394379305027455303462206911252639595320142038563689) := rfl
  have hBridge2 : q11EdgeS001G002082F04LogP2 = N3.frac (387511586014230443994562975364150645276212401) (846544591371308064241447872741896992959534398641) := rfl
  have hBridge3 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt4 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge8 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge10 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge9.trans hBridge8
  have hInt11 : (846544591371308064241447872741896992959534398641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (778887544613900825834394379305027455303462206911252639595320142038563689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (387511586014230443994562975364150645276212401 : Int) * (19685313967885562886201 : Int) * (778887544613900825834394379305027455303462206911252639595320142038563689 : Int) = (7628287236883418298469870788838738484563017854681663967679067978601 : Int) * 846544591371308064241447872741896992959534398641 * 920078578911229768579129 := rfl
  have hBridge15 : (q11EdgeS001G002082F04LogP2 * (q11EdgeS001G002082F04LogY ^ 2)) = N3.frac (7628287236883418298469870788838738484563017854681663967679067978601) (778887544613900825834394379305027455303462206911252639595320142038563689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (778887544613900825834394379305027455303462206911252639595320142038563689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (778887544613900825834394379305027455303462206911252639595320142038563689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7628287236883418298469870788838738484563017854681663967679067978601 : Int) * 778887544613900825834394379305027455303462206911252639595320142038563689 = (7628287236883418298469870788838738484563017854681663967679067978601 : Int) * 778887544613900825834394379305027455303462206911252639595320142038563689 := rfl
  have hBridge19 : (q11EdgeS001G002082F04LogP2 * (q11EdgeS001G002082F04LogY ^ 2)) = q11EdgeS001G002082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 2 q11EdgeS001G002082F04LogP2 q11EdgeS001G002082F04LogP3 q11EdgeS001G002082F04LogP2_exact hBridge19
theorem q11EdgeS001G002082F04LogP4_exact : (q11EdgeS001G002082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082F04LogP4 := by
  have hBridge1 : q11EdgeS001G002082F04LogP4 = N3.frac (150165229295264319843837053456764281638632363135980815017411982995987823038590580466184801) (716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881) := rfl
  have hBridge2 : q11EdgeS001G002082F04LogP3 = N3.frac (7628287236883418298469870788838738484563017854681663967679067978601) (778887544613900825834394379305027455303462206911252639595320142038563689) := rfl
  have hBridge3 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt4 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge8 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge10 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge9.trans hBridge8
  have hInt11 : (778887544613900825834394379305027455303462206911252639595320142038563689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7628287236883418298469870788838738484563017854681663967679067978601 : Int) * (19685313967885562886201 : Int) * (716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881 : Int) = (150165229295264319843837053456764281638632363135980815017411982995987823038590580466184801 : Int) * 778887544613900825834394379305027455303462206911252639595320142038563689 * 920078578911229768579129 := rfl
  have hBridge15 : (q11EdgeS001G002082F04LogP3 * (q11EdgeS001G002082F04LogY ^ 2)) = N3.frac (150165229295264319843837053456764281638632363135980815017411982995987823038590580466184801) (716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150165229295264319843837053456764281638632363135980815017411982995987823038590580466184801 : Int) * 716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881 = (150165229295264319843837053456764281638632363135980815017411982995987823038590580466184801 : Int) * 716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881 := rfl
  have hBridge19 : (q11EdgeS001G002082F04LogP3 * (q11EdgeS001G002082F04LogY ^ 2)) = q11EdgeS001G002082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 3 q11EdgeS001G002082F04LogP3 q11EdgeS001G002082F04LogP4 q11EdgeS001G002082F04LogP3_exact hBridge19
theorem q11EdgeS001G002082F04LogP5_exact : (q11EdgeS001G002082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082F04LogP5 := by
  have hBridge1 : q11EdgeS001G002082F04LogP5 = N3.frac (2956049685736805036240390035586651082629211006033372763307367743041869237554901245218730150569222111456598831001) (659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649) := rfl
  have hBridge2 : q11EdgeS001G002082F04LogP4 = N3.frac (150165229295264319843837053456764281638632363135980815017411982995987823038590580466184801) (716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881) := rfl
  have hBridge3 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt4 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge8 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge10 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge9.trans hBridge8
  have hInt11 : (716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150165229295264319843837053456764281638632363135980815017411982995987823038590580466184801 : Int) * (19685313967885562886201 : Int) * (659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649 : Int) = (2956049685736805036240390035586651082629211006033372763307367743041869237554901245218730150569222111456598831001 : Int) * 716637745180014947894426107926949657365839217633992582400556155535737716969279837919345502646881 * 920078578911229768579129 := rfl
  have hBridge15 : (q11EdgeS001G002082F04LogP4 * (q11EdgeS001G002082F04LogY ^ 2)) = N3.frac (2956049685736805036240390035586651082629211006033372763307367743041869237554901245218730150569222111456598831001) (659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2956049685736805036240390035586651082629211006033372763307367743041869237554901245218730150569222111456598831001 : Int) * 659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649 = (2956049685736805036240390035586651082629211006033372763307367743041869237554901245218730150569222111456598831001 : Int) * 659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649 := rfl
  have hBridge19 : (q11EdgeS001G002082F04LogP4 * (q11EdgeS001G002082F04LogY ^ 2)) = q11EdgeS001G002082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 4 q11EdgeS001G002082F04LogP4 q11EdgeS001G002082F04LogP5 q11EdgeS001G002082F04LogP4_exact hBridge19
theorem q11EdgeS001G002082F04LogP6_exact : (q11EdgeS001G002082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082F04LogP6 := by
  have hBridge1 : q11EdgeS001G002082F04LogP6 = N3.frac (58190766168398456757313535228207001797600554332219939559666259754908350976843383469005114249913748554664075318280790859895248193917201) (606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721) := rfl
  have hBridge2 : q11EdgeS001G002082F04LogP5 = N3.frac (2956049685736805036240390035586651082629211006033372763307367743041869237554901245218730150569222111456598831001) (659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649) := rfl
  have hBridge3 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hInt4 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge8 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge10 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge9.trans hBridge8
  have hInt11 : (659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2956049685736805036240390035586651082629211006033372763307367743041869237554901245218730150569222111456598831001 : Int) * (19685313967885562886201 : Int) * (606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721 : Int) = (58190766168398456757313535228207001797600554332219939559666259754908350976843383469005114249913748554664075318280790859895248193917201 : Int) * 659363038179376153972901507442229236205316967824096009208197204038204545742915344298924666891062374958371401155993546649 * 920078578911229768579129 := rfl
  have hBridge15 : (q11EdgeS001G002082F04LogP5 * (q11EdgeS001G002082F04LogY ^ 2)) = N3.frac (58190766168398456757313535228207001797600554332219939559666259754908350976843383469005114249913748554664075318280790859895248193917201) (606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58190766168398456757313535228207001797600554332219939559666259754908350976843383469005114249913748554664075318280790859895248193917201 : Int) * 606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721 = (58190766168398456757313535228207001797600554332219939559666259754908350976843383469005114249913748554664075318280790859895248193917201 : Int) * 606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721 := rfl
  have hBridge19 : (q11EdgeS001G002082F04LogP5 * (q11EdgeS001G002082F04LogY ^ 2)) = q11EdgeS001G002082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04LogY ^ 2) 5 q11EdgeS001G002082F04LogP5 q11EdgeS001G002082F04LogP6 q11EdgeS001G002082F04LogP5_exact hBridge19
def q11EdgeS001G002082F04LogPositive : QI := ⟨((2124381380569 : Rat) / 549755813888), ((4248762761203 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082F04LogPositive_exact : logPos q11EdgeS001G002082F04LogArgument q11EdgeS001G002082F04LogK = q11EdgeS001G002082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082F04LogArgument q11EdgeS001G002082F04LogK q11EdgeS001G002082F04LogDown q11EdgeS001G002082F04LogUp q11EdgeS001G002082F04LogY q11EdgeS001G002082F04LogH0 q11EdgeS001G002082F04LogP6 q11EdgeS001G002082F04LogPositive
    q11EdgeS001G002082F04LogDown_exact q11EdgeS001G002082F04LogUp_exact q11EdgeS001G002082F04LogY_exact q11EdgeS001G002082F04LogH0_exact q11EdgeS001G002082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F04LogDown = N3.frac (409451451989) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G002082F04LogUp = N3.frac (818902903979) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082F04LogY = N3.frac (-140304361899) (959207265877) := rfl
  have hBridge7 : q11EdgeS001G002082F04LogH0 = N3.frac (36526971520638365862271345075514983115918348973378925871340593236551162112468936771643773364906649241682689063284658919284) (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695) := rfl
  have hBridge8 : q11EdgeS001G002082F04LogP6 = N3.frac (58190766168398456757313535228207001797600554332219939559666259754908350976843383469005114249913748554664075318280790859895248193917201) (606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409451451989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409451451988 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959207265877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959207265876 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140304361899 : Int) * 1 < (0 : Int) * 959207265877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140304361898 rfl
  have hBridge16 : q11EdgeS001G002082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082F04LogY) = N3.frac (140304361899) (959207265877) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140304361899) (959207265877))
  have hInt18 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140304361899 : Int) * (36526971520638365862271345075514983115918348973378925871340593236551162112468936771643773364906649241682689063284658919284 : Int) * (34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515 : Int) = (-5124893431306111631444085989612565674892682702095531932312464505750425963656859045204456699299799501556501922058580098666000565960316 : Int) * 959207265877 * 36264967099865688468509582909322607991292433230325280506450846222101250015860343936440856679008430622710427063579645065695 := rfl
  have hBridge22 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0) = N3.frac (-5124893431306111631444085989612565674892682702095531932312464505750425963656859045204456699299799501556501922058580098666000565960316) (34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5124893431306111631444085989612565674892682702095531932312464505750425963656859045204456699299799501556501922058580098666000565960316 : Int) * (34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515 : Int) = (-10249786862612223262888171979225131349785365404191063864624929011500851927313718090408913398599599003113003844117160197332001131920632 : Int) * 1 * 34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0)) = N3.frac (-10249786862612223262888171979225131349785365404191063864624929011500851927313718090408913398599599003113003844117160197332001131920632) (34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (581918250181895649872256226244788965004650488979166873122890350476668747642235671839647325889890301835243920927951695592181522286981751669916594679604273317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140304361899 : Int) * (58190766168398456757313535228207001797600554332219939559666259754908350976843383469005114249913748554664075318280790859895248193917201 : Int) * (581918250181895649872256226244788965004650488979166873122890350476668747642235671839647325889890301835243920927951695592181522286981751669916594679604273317 : Int) = (8164418315671062654111220261669440733096291724870798676043321612312400317032344242878927599201740506749276607830261691306674307829785099545124699 : Int) * 959207265877 * 606665807154671349364320601608745944385419449208564966578916470974559395770993333488238511642950418150113160590273942258466187624534834109288721 := rfl
  have hBridge32 : ((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) = N3.frac (8164418315671062654111220261669440733096291724870798676043321612312400317032344242878927599201740506749276607830261691306674307829785099545124699) (581918250181895649872256226244788965004650488979166873122890350476668747642235671839647325889890301835243920927951695592181522286981751669916594679604273317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959207265877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140304361899 : Int) * (-140304361899 : Int) * (920078578911229768579129 : Int) = (19685313967885562886201 : Int) * 959207265877 * 959207265877 := rfl
  have hBridge37 : (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) = N3.frac (19685313967885562886201) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082F04LogY ^ 2) = (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogY) := pow_two q11EdgeS001G002082F04LogY
  have hBridge39 : (q11EdgeS001G002082F04LogY ^ 2) = N3.frac (19685313967885562886201) (920078578911229768579129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920078578911229768579129 - (19685313967885562886201 : Int) * 1) * (920078578911229768579129 : Int) = (900393264943344205692928 : Int) * 1 * 920078578911229768579129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2)) = N3.frac (900393264943344205692928) (920078578911229768579129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (581918250181895649872256226244788965004650488979166873122890350476668747642235671839647325889890301835243920927951695592181522286981751669916594679604273317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920078578911229768579129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (569467961998870348839359693773022395149450584197458823801925282643984515354806872656325755645382383640396345038699998180579792458149157497140415351744364544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900393264943344205692928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8164418315671062654111220261669440733096291724870798676043321612312400317032344242878927599201740506749276607830261691306674307829785099545124699 : Int) * 920078578911229768579129 * (569467961998870348839359693773022395149450584197458823801925282643984515354806872656325755645382383640396345038699998180579792458149157497140415351744364544 : Int) = (8164418315671062654111220261669440733096291724870798676043321612312400317032344242878927599201740506749276607830261691306674307829785099545124699 : Int) * 581918250181895649872256226244788965004650488979166873122890350476668747642235671839647325889890301835243920927951695592181522286981751669916594679604273317 * (900393264943344205692928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2))) = N3.frac (8164418315671062654111220261669440733096291724870798676043321612312400317032344242878927599201740506749276607830261691306674307829785099545124699) (569467961998870348839359693773022395149450584197458823801925282643984515354806872656325755645382383640396345038699998180579792458149157497140415351744364544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (569467961998870348839359693773022395149450584197458823801925282643984515354806872656325755645382383640396345038699998180579792458149157497140415351744364544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (284733980999435174419679846886511197574725292098729411900962641321992257677403436328162877822691191820198172519349999090289896229074578748570207675872182272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8164418315671062654111220261669440733096291724870798676043321612312400317032344242878927599201740506749276607830261691306674307829785099545124699 : Int) * (284733980999435174419679846886511197574725292098729411900962641321992257677403436328162877822691191820198172519349999090289896229074578748570207675872182272 : Int) = (8164418315671062654111220261669440733096291724870798676043321612312400317032344242878927599201740506749276607830261691306674307829785099545124699 : Int) * 1 * 569467961998870348839359693773022395149450584197458823801925282643984515354806872656325755645382383640396345038699998180579792458149157497140415351744364544 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2)))) = N3.frac (8164418315671062654111220261669440733096291724870798676043321612312400317032344242878927599201740506749276607830261691306674307829785099545124699) (284733980999435174419679846886511197574725292098729411900962641321992257677403436328162877822691191820198172519349999090289896229074578748570207675872182272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G002082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G002082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G002082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G002082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818902903979 : Int) * 549755813888 - (409451451989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G002082F04LogUp - q11EdgeS001G002082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818902903978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409451451989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (818902903978 : Int) = (1 : Int) * 1099511627776 * (409451451989 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082F04LogUp - q11EdgeS001G002082F04LogDown) / q11EdgeS001G002082F04LogDown) = N3.frac (1) (818902903978) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (284733980999435174419679846886511197574725292098729411900962641321992257677403436328162877822691191820198172519349999090289896229074578748570207675872182272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10249786862612223262888171979225131349785365404191063864624929011500851927313718090408913398599599003113003844117160197332001131920632 : Int) * 284733980999435174419679846886511197574725292098729411900962641321992257677403436328162877822691191820198172519349999090289896229074578748570207675872182272 - (8164418315671062654111220261669440733096291724870798676043321612312400317032344242878927599201740506749276607830261691306674307829785099545124699 : Int) * 34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515) * (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 : Int) = (-4614419529549451165562582207834000838198796309378613813116539155536223883045791623274212999127831297641454763083434784933853658885830959675880979213511703693 : Int) * 34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515 * 284733980999435174419679846886511197574725292098729411900962641321992257677403436328162877822691191820198172519349999090289896229074578748570207675872182272 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2))))) = N3.frac (-4614419529549451165562582207834000838198796309378613813116539155536223883045791623274212999127831297641454763083434784933853658885830959675880979213511703693) (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4614419529549451165562582207834000838198796309378613813116539155536223883045791623274212999127831297641454763083434784933853658885830959675880979213511703693 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960) * (1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000 : Int) = (5771181487697776191681025247294973668496801994748568604622132877055911011998731312203496237670190019472089084980919677886975725530279878842510811612665726565075575592094467 : Int) * 15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2))))) + ((q11EdgeS001G002082F04LogK : Rat) * L2.lo)) = N3.frac (5771181487697776191681025247294973668496801994748568604622132877055911011998731312203496237670190019472089084980919677886975725530279878842510811612665726565075575592094467) (1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (284733980999435174419679846886511197574725292098729411900962641321992257677403436328162877822691191820198172519349999090289896229074578748570207675872182272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10249786862612223262888171979225131349785365404191063864624929011500851927313718090408913398599599003113003844117160197332001131920632 : Int) * 284733980999435174419679846886511197574725292098729411900962641321992257677403436328162877822691191820198172519349999090289896229074578748570207675872182272 + (8164418315671062654111220261669440733096291724870798676043321612312400317032344242878927599201740506749276607830261691306674307829785099545124699 : Int) * 34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515) * (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 : Int) = (-4614419528651365150838765315881766609415157828738021723380751301171458505691427588400655132411149261729263307341014358072524872842096785814604618263547986803 : Int) * 34785619938981525049803324435624986025470685902418891317945802065794714717577403393142289601587290957042709286755256987895394996789515 * 284733980999435174419679846886511197574725292098729411900962641321992257677403436328162877822691191820198172519349999090289896229074578748570207675872182272 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2))))) = N3.frac (-4614419528651365150838765315881766609415157828738021723380751301171458505691427588400655132411149261729263307341014358072524872842096785814604618263547986803) (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818902903978 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4614419528651365150838765315881766609415157828738021723380751301171458505691427588400655132411149261729263307341014358072524872842096785814604618263547986803 : Int) * 818902903978 + (1 : Int) * 15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960) * (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 : Int) = (-4614419528632241554037611886680216523055722696283640460154181395827054594296473663285564594949114629471550886944248280983008160558053753573937355297698202483 : Int) * 15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 * 818902903978 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2))))) + ((q11EdgeS001G002082F04LogUp - q11EdgeS001G002082F04LogDown) / q11EdgeS001G002082F04LogDown)) = N3.frac (-4614419528632241554037611886680216523055722696283640460154181395827054594296473663285564594949114629471550886944248280983008160558053753573937355297698202483) (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4614419528632241554037611886680216523055722696283640460154181395827054594296473663285564594949114629471550886944248280983008160558053753573937355297698202483 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960) * (1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000 : Int) = (5771181487785248116617218001552518941581592030241229322411021532346681542191739318454345565636141920160088583903332034955181644343905472581232591404631984823611739735946493 : Int) * 15660368954968934593082391578758115866609891065430117654552945272709574172257188998048958280248015550110899488564249949965944292599101831171361422172970024960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2))))) + ((q11EdgeS001G002082F04LogUp - q11EdgeS001G002082F04LogDown) / q11EdgeS001G002082F04LogDown)) + ((q11EdgeS001G002082F04LogK : Rat) * L2.hi)) = N3.frac (5771181487785248116617218001552518941581592030241229322411021532346681542191739318454345565636141920160088583903332034955181644343905472581232591404631984823611739735946493) (1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248762761138 : Int) * 1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000 ≤ (5771181487697776191681025247294973668496801994748568604622132877055911011998731312203496237670190019472089084980919677886975725530279878842510811612665726565075575592094467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323338940591762895998349742832641064457171552477173765044688478977408020017129202983728465698052621937405283543908639318043526511323623412169730373123311723922408333115392 rfl
  have hInt115 : (5771181487697776191681025247294973668496801994748568604622132877055911011998731312203496237670190019472089084980919677886975725530279878842510811612665726565075575592094467 : Int) * 1099511627776 < ((4248762761138 : Int)+1) * 1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170150225188202942727922037062961721283670414669710929488940487612479043224561337143926399590492562208607927569472741713559742359898093580338339826172688276077591666884607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2))))) + ((q11EdgeS001G002082F04LogK : Rat) * L2.lo))) = N3.frac (4248762761138) 1099511627776 := root129_rdn_cert (4248762761138 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248762761203 : Int)-1) * 1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000 < (5771181487785248116617218001552518941581592030241229322411021532346681542191739318454345565636141920160088583903332034955181644343905472581232591404631984823611739735946493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916430901967329387327313368985995568763485572430078219667294859029424379220662209173270518014584205846528421047529104022613658629591476540296503129280196493788938468589567 rfl
  have hInt119 : (5771181487785248116617218001552518941581592030241229322411021532346681542191739318454345565636141920160088583903332034955181644343905472581232591404631984823611739735946493 : Int) * 1099511627776 ≤ (4248762761203 : Int) * 1493489165779965838726271779895602785740841967146884694533628966589887063241690540127654865288545184146013211113381381031603268871221716992508070199296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577058263812636451398958410909607216977356394716806474866334107560462684021028330954384347273960978299484790065852277008989610241630240452211567070015803506211061531410432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2))))) + ((q11EdgeS001G002082F04LogUp - q11EdgeS001G002082F04LogDown) / q11EdgeS001G002082F04LogDown)) + ((q11EdgeS001G002082F04LogK : Rat) * L2.hi))) = N3.frac (4248762761203) 1099511627776 := root129_rup_cert (4248762761203 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082F04LogPositive.lo = N3.frac (2124381380569) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G002082F04LogPositive.hi = N3.frac (4248762761203) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248762761138 : Int) * 549755813888 = (2124381380569 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2))))) + ((q11EdgeS001G002082F04LogK : Rat) * L2.lo))) = q11EdgeS001G002082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248762761203 : Int) * 1099511627776 = (4248762761203 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082F04LogY * q11EdgeS001G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082F04LogY) * q11EdgeS001G002082F04LogP6) / ((1 : Rat) - (q11EdgeS001G002082F04LogY ^ 2))))) + ((q11EdgeS001G002082F04LogUp - q11EdgeS001G002082F04LogDown) / q11EdgeS001G002082F04LogDown)) + ((q11EdgeS001G002082F04LogK : Rat) * L2.hi))) = q11EdgeS001G002082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082F04LogValue : QI := ⟨((2124381380569 : Rat) / 549755813888), ((4248762761203 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082F04LogValue_exact : logI q11EdgeS001G002082F04LogArgument = q11EdgeS001G002082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082F04LogArgument q11EdgeS001G002082F04LogK q11EdgeS001G002082F04LogPositive q11EdgeS001G002082F04LogValue q11EdgeS001G002082F04LogK_exact q11EdgeS001G002082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F04LogArgument = N3.frac (74637259543560508463451893906014108232162681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (74637259543560508463451893906014108232162681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74637259543560508463451893906014108232162680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082F04LogPositive.lo = N3.frac (2124381380569) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G002082F04LogPositive.hi = N3.frac (4248762761203) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G002082F04LogValue.lo = N3.frac (2124381380569) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G002082F04LogValue.hi = N3.frac (4248762761203) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124381380569 : Int) * 549755813888 = (2124381380569 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G002082F04LogPositive.lo = q11EdgeS001G002082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248762761203 : Int) * 1099511627776 = (4248762761203 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G002082F04LogPositive.hi = q11EdgeS001G002082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082F04AtanMagnitude : Rat := ((8638781555880261870709 : Rat) / 93342237725000000000)
def q11EdgeS001G002082F04AtanReduced : Rat := ((93342237725000000000 : Rat) / 8638781555880261870709)
def q11EdgeS001G002082F04AtanRatio : Rat := ((93342237725000000000 : Rat) / 8638781555880261870709)
def q11EdgeS001G002082F04AtanDown : Rat := ((742515561 : Rat) / 68719476736)
def q11EdgeS001G002082F04AtanUp : Rat := ((11880248977 : Rat) / 1099511627776)
def q11EdgeS001G002082F04AtanIndex : Nat := 0
theorem q11EdgeS001G002082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082F04AtanArgument = q11EdgeS001G002082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082F04AtanArgument = N3.frac (8638781555880261870709) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (8638781555880261870709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8638781555880261870709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082F04AtanMagnitude = N3.frac (8638781555880261870709) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8638781555880261870709 : Int) * 93342237725000000000 = (8638781555880261870709 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082F04AtanArgument = q11EdgeS001G002082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082F04AtanMagnitude = q11EdgeS001G002082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G002082F04AtanMagnitude = N3.frac (8638781555880261870709) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (8638781555880261870709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8545439318155261870708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (8638781555880261870709 : Int) = (93342237725000000000 : Int) * 1 * (8638781555880261870709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082F04AtanMagnitude) = N3.frac (93342237725000000000) (8638781555880261870709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082F04AtanReduced = N3.frac (93342237725000000000) (8638781555880261870709) := rfl
  have hInt14 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 8638781555880261870709 = (93342237725000000000 : Int) * 8638781555880261870709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082F04AtanMagnitude) = q11EdgeS001G002082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082F04AtanIndex_exact : atIdx q11EdgeS001G002082F04AtanReduced = q11EdgeS001G002082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G002082F04AtanReduced = N3.frac (93342237725000000000) (8638781555880261870709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8638781555880261870709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8638781555880261870708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 8638781555880261870709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7892043654080261870708 rfl
  have hBridge13 : q11EdgeS001G002082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082F04AtanIndex]
theorem q11EdgeS001G002082F04AtanRatio_exact : (q11EdgeS001G002082F04AtanReduced - (q11EdgeS001G002082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082F04AtanReduced * ((q11EdgeS001G002082F04AtanIndex : Rat) / 4)) = q11EdgeS001G002082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G002082F04AtanReduced = N3.frac (93342237725000000000) (8638781555880261870709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 8638781555880261870709) * (8638781555880261870709 : Int) = (93342237725000000000 : Int) * 8638781555880261870709 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082F04AtanReduced - ((q11EdgeS001G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (8638781555880261870709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8638781555880261870709 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082F04AtanReduced * ((q11EdgeS001G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082F04AtanReduced * ((q11EdgeS001G002082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (8638781555880261870709 : Int) = (93342237725000000000 : Int) * 8638781555880261870709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082F04AtanReduced - ((q11EdgeS001G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082F04AtanReduced * ((q11EdgeS001G002082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (8638781555880261870709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082F04AtanRatio = N3.frac (93342237725000000000) (8638781555880261870709) := rfl
  have hInt35 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8638781555880261870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 8638781555880261870709 = (93342237725000000000 : Int) * 8638781555880261870709 := rfl
  have hBridge38 : ((q11EdgeS001G002082F04AtanReduced - ((q11EdgeS001G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082F04AtanReduced * ((q11EdgeS001G002082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082F04AtanDown_exact : rdn q11EdgeS001G002082F04AtanRatio = q11EdgeS001G002082F04AtanDown := by
  have hBridge1 : q11EdgeS001G002082F04AtanRatio = N3.frac (93342237725000000000) (8638781555880261870709) := rfl
  have hInt2 : 0 < (8638781555880261870709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11880248976 : Int) * 8638781555880261870709 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8134937181497558356016 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((11880248976 : Int)+1) * 8638781555880261870709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503844374382703514692 rfl
  have hBridge5 : (rdn q11EdgeS001G002082F04AtanRatio) = N3.frac (11880248976) 1099511627776 := root129_rdn_cert (11880248976 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11880248976 : Int) * 68719476736 = (742515561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082F04AtanRatio) = q11EdgeS001G002082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082F04AtanUp_exact : rup q11EdgeS001G002082F04AtanRatio = q11EdgeS001G002082F04AtanUp := by
  have hBridge1 : q11EdgeS001G002082F04AtanRatio = N3.frac (93342237725000000000) (8638781555880261870709) := rfl
  have hInt2 : 0 < (8638781555880261870709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11880248977 : Int)-1) * 8638781555880261870709 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8134937181497558356015 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (11880248977 : Int) * 8638781555880261870709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503844374382703514693 rfl
  have hBridge5 : (rup q11EdgeS001G002082F04AtanRatio) = N3.frac (11880248977) 1099511627776 := root129_rup_cert (11880248977 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082F04AtanUp = N3.frac (11880248977) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11880248977 : Int) * 1099511627776 = (11880248977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082F04AtanRatio) = q11EdgeS001G002082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082F04AtanH0 : Rat := ((904153709256974880988061056458460969296844757243541065886233839248001139360898603844539881465694053308225857517 : Rat) / (385 * 2 ^ 360))
def q11EdgeS001G002082F04AtanH1 : Rat := ((191456034869997648584511373480174277569622630941706997842918556542633326758337005998945449 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS001G002082F04AtanH2 : Rat := ((8108370291822801680094145128961599735902424998940442258333461477197 : Rat) / (385 * 2 ^ 216))
def q11EdgeS001G002082F04AtanH3 : Rat := ((245285924244388113749681820710071106760291815 : Rat) / (77 * 2 ^ 144))
def q11EdgeS001G002082F04AtanH4 : Rat := ((51941069347341153048167 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G002082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082F04AtanP1 : Rat := ((551329358327144721 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G002082F04AtanP2 : Rat := ((303964061353421142111061904478167841 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G002082F04AtanP3 : Rat := ((167584310900494527429210366425630298549014946935117361 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G002082F04AtanP4 : Rat := ((92394150594466372323579482706243379818997333494106521934703012166601281 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G002082F04AtanP5 : Rat := ((50939607760428722024006729980084796778616271528000558687546162881087270428809979590987601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G002082F04AtanP6 : Rat := ((28084501259993608886890980134529740774972153508368345959934135036274690777842042012976887780599490843604321 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G002082F04AtanH6_exact : hsum (-q11EdgeS001G002082F04AtanDown ^ 2) 6 0 = q11EdgeS001G002082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge8 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (-551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082F04AtanH5_exact : hsum (-q11EdgeS001G002082F04AtanDown ^ 2) 5 1 = q11EdgeS001G002082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge8 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (-551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-551329358327144721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH6)) = q11EdgeS001G002082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F04AtanDown ^ 2) 5 0 q11EdgeS001G002082F04AtanH6 q11EdgeS001G002082F04AtanH5 q11EdgeS001G002082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bdcc252db697fa53 : q11EdgeS001G002082F04AtanH4 = N3.frac (51941069347341153048167) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanH4_exact : hsum (-q11EdgeS001G002082F04AtanDown ^ 2) 4 2 = q11EdgeS001G002082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge8 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (-551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F04AtanH4 = N3.frac (51941069347341153048167) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_bdcc252db697fa53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-551329358327144721 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-551329358327144721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH5) = N3.frac (-551329358327144721) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-551329358327144721 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51941069347341153048167 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH5)) = N3.frac (51941069347341153048167) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51941069347341153048167 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51941069347341153048167 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH5)) = q11EdgeS001G002082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F04AtanDown ^ 2) 4 1 q11EdgeS001G002082F04AtanH5 q11EdgeS001G002082F04AtanH4 q11EdgeS001G002082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e2d441fa16c87ad : q11EdgeS001G002082F04AtanH3 = N3.frac (245285924244388113749681820710071106760291815) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanH3_exact : hsum (-q11EdgeS001G002082F04AtanDown ^ 2) 3 3 = q11EdgeS001G002082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge8 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (-551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F04AtanH3 = N3.frac (245285924244388113749681820710071106760291815) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_8e2d441fa16c87ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F04AtanH4 = N3.frac (51941069347341153048167) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_bdcc252db697fa53
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-551329358327144721 : Int) * (51941069347341153048167 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-3181848492677258173011469865838543641823 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH4) = N3.frac (-3181848492677258173011469865838543641823) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-3181848492677258173011469865838543641823 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245285924244388113749681820710071106760291815 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH4)) = N3.frac (245285924244388113749681820710071106760291815) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245285924244388113749681820710071106760291815 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245285924244388113749681820710071106760291815 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH4)) = q11EdgeS001G002082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F04AtanDown ^ 2) 3 2 q11EdgeS001G002082F04AtanH4 q11EdgeS001G002082F04AtanH3 q11EdgeS001G002082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5f45e1426b35e94 : q11EdgeS001G002082F04AtanH2 = N3.frac (8108370291822801680094145128961599735902424998940442258333461477197) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanH2_exact : hsum (-q11EdgeS001G002082F04AtanDown ^ 2) 2 4 = q11EdgeS001G002082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge8 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (-551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F04AtanH2 = N3.frac (8108370291822801680094145128961599735902424998940442258333461477197) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f5f45e1426b35e94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F04AtanH3 = N3.frac (245285924244388113749681820710071106760291815) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_8e2d441fa16c87ad
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-551329358327144721 : Int) * (245285924244388113749681820710071106760291815 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-135233331220339129108600536204710530499469380367861649696758615 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH3) = N3.frac (-135233331220339129108600536204710530499469380367861649696758615) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-135233331220339129108600536204710530499469380367861649696758615 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8108370291822801680094145128961599735902424998940442258333461477197 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH3)) = N3.frac (8108370291822801680094145128961599735902424998940442258333461477197) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8108370291822801680094145128961599735902424998940442258333461477197 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8108370291822801680094145128961599735902424998940442258333461477197 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH3)) = q11EdgeS001G002082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F04AtanDown ^ 2) 2 3 q11EdgeS001G002082F04AtanH3 q11EdgeS001G002082F04AtanH2 q11EdgeS001G002082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4012a1a57b06ae37 : q11EdgeS001G002082F04AtanH1 = N3.frac (191456034869997648584511373480174277569622630941706997842918556542633326758337005998945449) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanH1_exact : hsum (-q11EdgeS001G002082F04AtanDown ^ 2) 1 5 = q11EdgeS001G002082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge8 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (-551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F04AtanH1 = N3.frac (191456034869997648584511373480174277569622630941706997842918556542633326758337005998945449) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4012a1a57b06ae37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F04AtanH2 = N3.frac (8108370291822801680094145128961599735902424998940442258333461477197) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f5f45e1426b35e94
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-551329358327144721 : Int) * (8108370291822801680094145128961599735902424998940442258333461477197 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-4470382590069548436930685450581956350995705090624457220024853744359863829447860427037 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH2) = N3.frac (-4470382590069548436930685450581956350995705090624457220024853744359863829447860427037) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-4470382590069548436930685450581956350995705090624457220024853744359863829447860427037 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191456034869997648584511373480174277569622630941706997842918556542633326758337005998945449 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH2)) = N3.frac (191456034869997648584511373480174277569622630941706997842918556542633326758337005998945449) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191456034869997648584511373480174277569622630941706997842918556542633326758337005998945449 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191456034869997648584511373480174277569622630941706997842918556542633326758337005998945449 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH2)) = q11EdgeS001G002082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F04AtanDown ^ 2) 1 4 q11EdgeS001G002082F04AtanH2 q11EdgeS001G002082F04AtanH1 q11EdgeS001G002082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d2bb382f8b428316 : q11EdgeS001G002082F04AtanH0 = N3.frac (904153709256974880988061056458460969296844757243541065886233839248001139360898603844539881465694053308225857517) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanH0_exact : hsum (-q11EdgeS001G002082F04AtanDown ^ 2) 0 6 = q11EdgeS001G002082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge8 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (-551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082F04AtanH0 = N3.frac (904153709256974880988061056458460969296844757243541065886233839248001139360898603844539881465694053308225857517) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d2bb382f8b428316
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082F04AtanH1 = N3.frac (191456034869997648584511373480174277569622630941706997842918556542633326758337005998945449) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4012a1a57b06ae37
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-551329358327144721 : Int) * (191456034869997648584511373480174277569622630941706997842918556542633326758337005998945449 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-35185110950911749388973305433786242793024086162084336073184791899335308225646888984232912441897359069108243 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH1) = N3.frac (-35185110950911749388973305433786242793024086162084336073184791899335308225646888984232912441897359069108243) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-35185110950911749388973305433786242793024086162084336073184791899335308225646888984232912441897359069108243 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (904153709256974880988061056458460969296844757243541065886233839248001139360898603844539881465694053308225857517 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH1)) = N3.frac (904153709256974880988061056458460969296844757243541065886233839248001139360898603844539881465694053308225857517) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (904153709256974880988061056458460969296844757243541065886233839248001139360898603844539881465694053308225857517 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (904153709256974880988061056458460969296844757243541065886233839248001139360898603844539881465694053308225857517 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082F04AtanDown ^ 2)) * q11EdgeS001G002082F04AtanH1)) = q11EdgeS001G002082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082F04AtanDown ^ 2) 0 5 q11EdgeS001G002082F04AtanH1 q11EdgeS001G002082F04AtanH0 q11EdgeS001G002082F04AtanH1_exact hBridge33
theorem q11EdgeS001G002082F04AtanP0_exact : (q11EdgeS001G002082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G002082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a29390442fc05c83 : q11EdgeS001G002082F04AtanP1 = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanP1_exact : (q11EdgeS001G002082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G002082F04AtanP1 = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a29390442fc05c83
  have hBridge2 : q11EdgeS001G002082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge10 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (551329358327144721 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F04AtanP0 * (q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551329358327144721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (551329358327144721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F04AtanP0 * (q11EdgeS001G002082F04AtanDown ^ 2)) = q11EdgeS001G002082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04AtanDown ^ 2) 0 q11EdgeS001G002082F04AtanP0 q11EdgeS001G002082F04AtanP1 q11EdgeS001G002082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7c184abe428da0d : q11EdgeS001G002082F04AtanP2 = N3.frac (303964061353421142111061904478167841) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanP2_exact : (q11EdgeS001G002082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G002082F04AtanP2 = N3.frac (303964061353421142111061904478167841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e7c184abe428da0d
  have hBridge2 : q11EdgeS001G002082F04AtanP1 = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_a29390442fc05c83
  have hBridge3 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge10 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (551329358327144721 : Int) * (551329358327144721 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (303964061353421142111061904478167841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F04AtanP1 * (q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (303964061353421142111061904478167841) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303964061353421142111061904478167841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (303964061353421142111061904478167841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F04AtanP1 * (q11EdgeS001G002082F04AtanDown ^ 2)) = q11EdgeS001G002082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04AtanDown ^ 2) 1 q11EdgeS001G002082F04AtanP1 q11EdgeS001G002082F04AtanP2 q11EdgeS001G002082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_092857ab662d9eac : q11EdgeS001G002082F04AtanP3 = N3.frac (167584310900494527429210366425630298549014946935117361) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanP3_exact : (q11EdgeS001G002082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G002082F04AtanP3 = N3.frac (167584310900494527429210366425630298549014946935117361) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_092857ab662d9eac
  have hBridge2 : q11EdgeS001G002082F04AtanP2 = N3.frac (303964061353421142111061904478167841) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e7c184abe428da0d
  have hBridge3 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge10 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303964061353421142111061904478167841 : Int) * (551329358327144721 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (167584310900494527429210366425630298549014946935117361 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F04AtanP2 * (q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (167584310900494527429210366425630298549014946935117361) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167584310900494527429210366425630298549014946935117361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (167584310900494527429210366425630298549014946935117361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F04AtanP2 * (q11EdgeS001G002082F04AtanDown ^ 2)) = q11EdgeS001G002082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04AtanDown ^ 2) 2 q11EdgeS001G002082F04AtanP2 q11EdgeS001G002082F04AtanP3 q11EdgeS001G002082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fdc5c4fc51a510c6 : q11EdgeS001G002082F04AtanP4 = N3.frac (92394150594466372323579482706243379818997333494106521934703012166601281) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanP4_exact : (q11EdgeS001G002082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G002082F04AtanP4 = N3.frac (92394150594466372323579482706243379818997333494106521934703012166601281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fdc5c4fc51a510c6
  have hBridge2 : q11EdgeS001G002082F04AtanP3 = N3.frac (167584310900494527429210366425630298549014946935117361) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_092857ab662d9eac
  have hBridge3 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge10 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167584310900494527429210366425630298549014946935117361 : Int) * (551329358327144721 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (92394150594466372323579482706243379818997333494106521934703012166601281 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F04AtanP3 * (q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (92394150594466372323579482706243379818997333494106521934703012166601281) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92394150594466372323579482706243379818997333494106521934703012166601281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (92394150594466372323579482706243379818997333494106521934703012166601281 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F04AtanP3 * (q11EdgeS001G002082F04AtanDown ^ 2)) = q11EdgeS001G002082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04AtanDown ^ 2) 3 q11EdgeS001G002082F04AtanP3 q11EdgeS001G002082F04AtanP4 q11EdgeS001G002082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_269b7ae370cf9c9c : q11EdgeS001G002082F04AtanP5 = N3.frac (50939607760428722024006729980084796778616271528000558687546162881087270428809979590987601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanP5_exact : (q11EdgeS001G002082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G002082F04AtanP5 = N3.frac (50939607760428722024006729980084796778616271528000558687546162881087270428809979590987601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_269b7ae370cf9c9c
  have hBridge2 : q11EdgeS001G002082F04AtanP4 = N3.frac (92394150594466372323579482706243379818997333494106521934703012166601281) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fdc5c4fc51a510c6
  have hBridge3 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge10 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92394150594466372323579482706243379818997333494106521934703012166601281 : Int) * (551329358327144721 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (50939607760428722024006729980084796778616271528000558687546162881087270428809979590987601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F04AtanP4 * (q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (50939607760428722024006729980084796778616271528000558687546162881087270428809979590987601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50939607760428722024006729980084796778616271528000558687546162881087270428809979590987601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (50939607760428722024006729980084796778616271528000558687546162881087270428809979590987601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F04AtanP4 * (q11EdgeS001G002082F04AtanDown ^ 2)) = q11EdgeS001G002082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04AtanDown ^ 2) 4 q11EdgeS001G002082F04AtanP4 q11EdgeS001G002082F04AtanP5 q11EdgeS001G002082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_022a160757b1785a : q11EdgeS001G002082F04AtanP6 = N3.frac (28084501259993608886890980134529740774972153508368345959934135036274690777842042012976887780599490843604321) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanP6_exact : (q11EdgeS001G002082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G002082F04AtanP6 = N3.frac (28084501259993608886890980134529740774972153508368345959934135036274690777842042012976887780599490843604321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_022a160757b1785a
  have hBridge2 : q11EdgeS001G002082F04AtanP5 = N3.frac (50939607760428722024006729980084796778616271528000558687546162881087270428809979590987601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_269b7ae370cf9c9c
  have hBridge3 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742515561 : Int) * (742515561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551329358327144721 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082F04AtanDown ^ 2) = (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanDown) := pow_two q11EdgeS001G002082F04AtanDown
  have hBridge10 : (q11EdgeS001G002082F04AtanDown ^ 2) = N3.frac (551329358327144721) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50939607760428722024006729980084796778616271528000558687546162881087270428809979590987601 : Int) * (551329358327144721 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (28084501259993608886890980134529740774972153508368345959934135036274690777842042012976887780599490843604321 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082F04AtanP5 * (q11EdgeS001G002082F04AtanDown ^ 2)) = N3.frac (28084501259993608886890980134529740774972153508368345959934135036274690777842042012976887780599490843604321) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28084501259993608886890980134529740774972153508368345959934135036274690777842042012976887780599490843604321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (28084501259993608886890980134529740774972153508368345959934135036274690777842042012976887780599490843604321 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082F04AtanP5 * (q11EdgeS001G002082F04AtanDown ^ 2)) = q11EdgeS001G002082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082F04AtanDown ^ 2) 5 q11EdgeS001G002082F04AtanP5 q11EdgeS001G002082F04AtanP6 q11EdgeS001G002082F04AtanP5_exact hBridge19
def q11EdgeS001G002082F04AtanSeries : QI := ⟨((41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591 : Rat) / (5005 * 2 ^ 468)), ((41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS001G002082F04AtanShifted : QI := ⟨((41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591 : Rat) / (5005 * 2 ^ 468)), ((41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS001G002082F04AtanPositive : QI := ⟨((113499625680043699651780118153932701965930458773217785425013371651867381006310900545606357915116115989916414497892441539681076132607103301282244826664224478363 : Rat) / (95462799072265625 * 2 ^ 468)), ((113499625680109871354619805126459717905608747999503218732532292980610309557628341396799882203061503326147684321175722299353030431764750790925061757633350019941 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS001G002082F04AtanValue : QI := ⟨((1715229039503 : Rat) / 1099511627776), ((1715229039505 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ee80aa209c287d3d : q11EdgeS001G002082F04AtanSeries.lo = N3.frac (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6edc5f0fa101aea4 : q11EdgeS001G002082F04AtanSeries.hi = N3.frac (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanSeries_exact : atser q11EdgeS001G002082F04AtanRatio = q11EdgeS001G002082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082F04AtanRatio q11EdgeS001G002082F04AtanDown q11EdgeS001G002082F04AtanUp q11EdgeS001G002082F04AtanH0 q11EdgeS001G002082F04AtanP6 q11EdgeS001G002082F04AtanSeries
    q11EdgeS001G002082F04AtanDown_exact q11EdgeS001G002082F04AtanUp_exact q11EdgeS001G002082F04AtanH0_exact q11EdgeS001G002082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F04AtanDown = N3.frac (742515561) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G002082F04AtanUp = N3.frac (11880248977) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082F04AtanH0 = N3.frac (904153709256974880988061056458460969296844757243541065886233839248001139360898603844539881465694053308225857517) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d2bb382f8b428316
  have hBridge7 : q11EdgeS001G002082F04AtanP6 = N3.frac (28084501259993608886890980134529740774972153508368345959934135036274690777842042012976887780599490843604321) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_022a160757b1785a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (742515561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742515561 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (742515561 : Int) * (904153709256974880988061056458460969296844757243541065886233839248001139360898603844539881465694053308225857517 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (671348198659173596919758389638506819814050460454596708163054881326413384121196808297745286873373322246521228508941322037 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanH0) = N3.frac (671348198659173596919758389638506819814050460454596708163054881326413384121196808297745286873373322246521228508941322037) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (742515561 : Int) * (28084501259993608886890980134529740774972153508368345959934135036274690777842042012976887780599490843604321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (20853179208469361359064441660430205942713023321644240595082577799509257373010910194651103110445875860053225669339081 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanP6) = N3.frac (20853179208469361359064441660430205942713023321644240595082577799509257373010910194651103110445875860053225669339081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20853179208469361359064441660430205942713023321644240595082577799509257373010910194651103110445875860053225669339081 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (20853179208469361359064441660430205942713023321644240595082577799509257373010910194651103110445875860053225669339081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanP6) / (13 : Rat)) = N3.frac (20853179208469361359064441660430205942713023321644240595082577799509257373010910194651103110445875860053225669339081) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((671348198659173596919758389638506819814050460454596708163054881326413384121196808297745286873373322246521228508941322037 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (20853179208469361359064441660430205942713023321644240595082577799509257373010910194651103110445875860053225669339081 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanH0) - ((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanP6) / (13 : Rat))) = N3.frac (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((671348198659173596919758389638506819814050460454596708163054881326413384121196808297745286873373322246521228508941322037 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (20853179208469361359064441660430205942713023321644240595082577799509257373010910194651103110445875860053225669339081 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (41214579011878915286808160928179919669726118253805003608216732424931882425367030874513991966519650425423493583358831415332427455178573742789961 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanH0) + ((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanP6) / (13 : Rat))) = N3.frac (41214579011878915286808160928179919669726118253805003608216732424931882425367030874513991966519650425423493583358831415332427455178573742789961) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11880248977 : Int) * 68719476736 - (742515561 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G002082F04AtanUp - q11EdgeS001G002082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((41214579011878915286808160928179919669726118253805003608216732424931882425367030874513991966519650425423493583358831415332427455178573742789961 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanH0) + ((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G002082F04AtanUp - q11EdgeS001G002082F04AtanDown)) = N3.frac (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082F04AtanSeries.lo = N3.frac (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ee80aa209c287d3d
  have hBridge52 : q11EdgeS001G002082F04AtanSeries.hi = N3.frac (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6edc5f0fa101aea4
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanH0) - ((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanP6) / (13 : Rat))) = q11EdgeS001G002082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanH0) + ((q11EdgeS001G002082F04AtanDown * q11EdgeS001G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G002082F04AtanUp - q11EdgeS001G002082F04AtanDown)) = q11EdgeS001G002082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bf8895cd1b16fde9 : q11EdgeS001G002082F04AtanShifted.lo = N3.frac (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9d53c611b74e607 : q11EdgeS001G002082F04AtanShifted.hi = N3.frac (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanShifted_exact : atanS q11EdgeS001G002082F04AtanReduced = q11EdgeS001G002082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082F04AtanReduced q11EdgeS001G002082F04AtanRatio q11EdgeS001G002082F04AtanIndex q11EdgeS001G002082F04AtanSeries q11EdgeS001G002082F04AtanShifted
    q11EdgeS001G002082F04AtanIndex_exact q11EdgeS001G002082F04AtanRatio_exact q11EdgeS001G002082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F04AtanSeries.lo = N3.frac (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ee80aa209c287d3d
  have hBridge5 : q11EdgeS001G002082F04AtanSeries.hi = N3.frac (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6edc5f0fa101aea4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082F04AtanSeries.lo) = N3.frac (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082F04AtanSeries.hi) = N3.frac (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082F04AtanShifted.lo = N3.frac (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bf8895cd1b16fde9
  have hBridge17 : q11EdgeS001G002082F04AtanShifted.hi = N3.frac (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c9d53c611b74e607
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082F04AtanSeries.lo) = q11EdgeS001G002082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082F04AtanSeries.hi) = q11EdgeS001G002082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3d3f525ae8e32564 : q11EdgeS001G002082F04AtanPositive.lo = N3.frac (113499625680043699651780118153932701965930458773217785425013371651867381006310900545606357915116115989916414497892441539681076132607103301282244826664224478363) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f30bf23bc97177a : q11EdgeS001G002082F04AtanPositive.hi = N3.frac (113499625680109871354619805126459717905608747999503218732532292980610309557628341396799882203061503326147684321175722299353030431764750790925061757633350019941) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082F04AtanPositive_exact : atanP q11EdgeS001G002082F04AtanMagnitude = q11EdgeS001G002082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082F04AtanMagnitude q11EdgeS001G002082F04AtanReduced q11EdgeS001G002082F04AtanShifted q11EdgeS001G002082F04AtanPositive
    q11EdgeS001G002082F04AtanReduced_exact q11EdgeS001G002082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F04AtanMagnitude = N3.frac (8638781555880261870709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (8638781555880261870709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8545439318155261870708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082F04AtanShifted.lo = N3.frac (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bf8895cd1b16fde9
  have hBridge24 : q11EdgeS001G002082F04AtanShifted.hi = N3.frac (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c9d53c611b74e607
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (41214579015348218241576830521227410417635151737729845498780722914613945000611075785905781027348418401061298230453192168047883674429577657767241 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113499625680043699651780118153932701965930458773217785425013371651867381006310900545606357915116115989916414497892441539681076132607103301282244826664224478363 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082F04AtanShifted.hi) = N3.frac (113499625680043699651780118153932701965930458773217785425013371651867381006310900545606357915116115989916414497892441539681076132607103301282244826664224478363) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (41214579011878915286808144871231929148317871774184925076958156535903924759301772660929086344391473207022643702009436372008015214194808351697591 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113499625680109871354619805126459717905608747999503218732532292980610309557628341396799882203061503326147684321175722299353030431764750790925061757633350019941 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082F04AtanShifted.lo) = N3.frac (113499625680109871354619805126459717905608747999503218732532292980610309557628341396799882203061503326147684321175722299353030431764750790925061757633350019941) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082F04AtanPositive.lo = N3.frac (113499625680043699651780118153932701965930458773217785425013371651867381006310900545606357915116115989916414497892441539681076132607103301282244826664224478363) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3d3f525ae8e32564
  have hBridge46 : q11EdgeS001G002082F04AtanPositive.hi = N3.frac (113499625680109871354619805126459717905608747999503218732532292980610309557628341396799882203061503326147684321175722299353030431764750790925061757633350019941) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6f30bf23bc97177a
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (113499625680043699651780118153932701965930458773217785425013371651867381006310900545606357915116115989916414497892441539681076132607103301282244826664224478363 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113499625680043699651780118153932701965930458773217785425013371651867381006310900545606357915116115989916414497892441539681076132607103301282244826664224478363 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082F04AtanShifted.hi) = q11EdgeS001G002082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (113499625680109871354619805126459717905608747999503218732532292980610309557628341396799882203061503326147684321175722299353030431764750790925061757633350019941 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113499625680109871354619805126459717905608747999503218732532292980610309557628341396799882203061503326147684321175722299353030431764750790925061757633350019941 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082F04AtanShifted.lo) = q11EdgeS001G002082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082F04AtanValue_exact : atanI q11EdgeS001G002082F04AtanArgument = q11EdgeS001G002082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082F04AtanArgument q11EdgeS001G002082F04AtanMagnitude q11EdgeS001G002082F04AtanPositive q11EdgeS001G002082F04AtanValue
    q11EdgeS001G002082F04AtanMagnitude_exact q11EdgeS001G002082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F04AtanArgument = N3.frac (8638781555880261870709) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (8638781555880261870709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8638781555880261870709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082F04AtanPositive.lo = N3.frac (113499625680043699651780118153932701965930458773217785425013371651867381006310900545606357915116115989916414497892441539681076132607103301282244826664224478363) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3d3f525ae8e32564
  have hBridge10 : q11EdgeS001G002082F04AtanPositive.hi = N3.frac (113499625680109871354619805126459717905608747999503218732532292980610309557628341396799882203061503326147684321175722299353030431764750790925061757633350019941) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6f30bf23bc97177a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1715229039503 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (113499625680043699651780118153932701965930458773217785425013371651867381006310900545606357915116115989916414497892441539681076132607103301282244826664224478363 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22861487291551270171914777802099714132668986996822887684138097527537769893099876771953709907589227907722384240205757127246942721009884976136424389566621810688 rfl
  have hInt13 : (113499625680043699651780118153932701965930458773217785425013371651867381006310900545606357915116115989916414497892441539681076132607103301282244826664224478363 : Int) * 1099511627776 < ((1715229039503 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 49895069010438979572072535367489539756130513207977650150039071410444222847051255352998014268858505004909944172581487283899870902014442089463575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS001G002082F04AtanPositive.lo) = N3.frac (1715229039503) 1099511627776 := root129_rdn_cert (1715229039503 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1715229039505 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (113499625680109871354619805126459717905608747999503218732532292980610309557628341396799882203061503326147684321175722299353030431764750790925061757633350019941 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22861487691535005165408152604084473203889868739639119935783115897860716747339626876026150381601599584757948659950839958006386073959302506372273809290969481215 rfl
  have hInt17 : (113499625680109871354619805126459717905608747999503218732532292980610309557628341396799882203061503326147684321175722299353030431764750790925061757633350019941 : Int) * 1099511627776 ≤ (1715229039505 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 49895068610455244578579160565504780684909631465161417898394053040121275992811505248925573794846133327874379752836404453140427549065024559227726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS001G002082F04AtanPositive.hi) = N3.frac (1715229039505) 1099511627776 := root129_rup_cert (1715229039505 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082F04AtanValue.lo = N3.frac (1715229039503) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G002082F04AtanValue.hi = N3.frac (1715229039505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715229039503 : Int) * 1099511627776 = (1715229039503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082F04AtanPositive.lo) = q11EdgeS001G002082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715229039505 : Int) * 1099511627776 = (1715229039505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082F04AtanPositive.hi) = q11EdgeS001G002082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082F04 : EV := ⟨⟨((112551936307 : Rat) / 17179869184), ((7203323923873 : Rat) / 1099511627776)⟩, ⟨((2124381380569 : Rat) / 1099511627776), ((4248762761203 : Rat) / 2199023255552)⟩, ⟨((1715229039503 : Rat) / 1099511627776), ((1715229039505 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G002082F04AtU_exact : edge q11EdgeS001G002082F04U q11EdgeS001G002082Y = q11EdgeS001G002082F04 := by
  refine q11Edge082_exact q11EdgeS001G002082F04U q11EdgeS001G002082Y q11EdgeS001G002082F04LogArgument q11EdgeS001G002082F04AtanArgument q11EdgeS001G002082F04LogValue q11EdgeS001G002082F04AtanValue q11EdgeS001G002082F04
    q11EdgeS001G002082F04LogArgument_exact q11EdgeS001G002082F04AtanArgument_exact q11EdgeS001G002082F04LogValue_exact q11EdgeS001G002082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082F04U = N3.frac (8638781555880261870709) (1251329154416355205000) := rfl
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
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (8638781555880261870709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8638781555880261870709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082F04LogValue.lo = N3.frac (2124381380569) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G002082F04LogValue.hi = N3.frac (4248762761203) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124381380569 : Int) * (1099511627776 : Int) = (2124381380569 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.lo) = N3.frac (2124381380569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248762761203 : Int) * (2199023255552 : Int) = (4248762761203 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.hi) = N3.frac (4248762761203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082F04AtanValue.lo = N3.frac (1715229039503) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G002082F04AtanValue.hi = N3.frac (1715229039505) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124381380569 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024869752793 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024869752793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8638781555880261870709 : Int) * (1024869752793 : Int) * (1375850955455892370686560174080000 : Int) = (8853625917607731898941636557640237 : Int) * 1251329154416355205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.lo) - (1 : Rat))) = N3.frac (8853625917607731898941636557640237) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (1715229039503 : Int) * (4299534235799663658395500544 : Int) = (500322864869101380783359375 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082F04AtanValue.lo) = N3.frac (500322864869101380783359375) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8853625917607731898941636557640237 : Int) * 4299534235799663658395500544 + (500322864869101380783359375 : Int) * 1375850955455892370686560174080000) * (1375850955455892370686560174080000 : Int) = (9013729234365844340792311557640237 : Int) * 1375850955455892370686560174080000 * 4299534235799663658395500544 := rfl
  have hBridge57 : ((q11EdgeS001G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F04AtanValue.lo)) = N3.frac (9013729234365844340792311557640237) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248762761203 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049739505651 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049739505651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8638781555880261870709 : Int) * (2049739505651 : Int) * (2751701910911784741373120348160000 : Int) = (17707251835776984599015490136876559 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.hi) - (1 : Rat))) = N3.frac (17707251835776984599015490136876559) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (1715229039505 : Int) * (4299534235799663658395500544 : Int) = (500322864869684769769140625 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082F04AtanValue.hi) = N3.frac (500322864869684769769140625) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17707251835776984599015490136876559 : Int) * 4299534235799663658395500544 + (500322864869684769769140625 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (18027458469293582851667740136876559 : Int) * 2751701910911784741373120348160000 * 4299534235799663658395500544 := rfl
  have hBridge77 : ((q11EdgeS001G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F04AtanValue.hi)) = N3.frac (18027458469293582851667740136876559) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375850955455892370686560174080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7203323923648 : Int) * 1375850955455892370686560174080000 ≤ (9013729234365844340792311557640237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319406026091065552355524620582912 rfl
  have hInt80 : (9013729234365844340792311557640237 : Int) * 1099511627776 < ((7203323923648 : Int)+1) * 1375850955455892370686560174080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056444929364826818331035553497087 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F04AtanValue.lo))) = N3.frac (7203323923648) 1099511627776 := root129_rdn_cert (7203323923648 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7203323923873 : Int)-1) * 2751701910911784741373120348160000 < (18027458469293582851667740136876559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2066757593874946668136455192182783 rfl
  have hInt84 : (18027458469293582851667740136876559 : Int) * 1099511627776 ≤ (7203323923873 : Int) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 684944317036838073236665155977216 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F04AtanValue.hi))) = N3.frac (7203323923873) 1099511627776 := root129_rup_cert (7203323923873 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082F04.g.lo = N3.frac (112551936307) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7203323923648 : Int) * 17179869184 = (112551936307 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F04AtanValue.lo))) = q11EdgeS001G002082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082F04.g.hi = N3.frac (7203323923873) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7203323923873 : Int) * 1099511627776 = (7203323923873 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082F04AtanValue.hi))) = q11EdgeS001G002082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082F04.l.lo = N3.frac (2124381380569) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124381380569 : Int) * 1099511627776 = (2124381380569 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.lo) = q11EdgeS001G002082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082F04.l.hi = N3.frac (4248762761203) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248762761203 : Int) * 2199023255552 = (4248762761203 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082F04LogValue.hi) = q11EdgeS001G002082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082F04.a.lo = N3.frac (1715229039503) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715229039503 : Int) * 1099511627776 = (1715229039503 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G002082F04AtanValue.lo = q11EdgeS001G002082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082F04.a.hi = N3.frac (1715229039505) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715229039505 : Int) * 1099511627776 = (1715229039505 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G002082F04AtanValue.hi = q11EdgeS001G002082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082F04_exact : edge (q11EdgeS001G002082X + frequencyEdge 4) q11EdgeS001G002082Y = q11EdgeS001G002082F04 := by
  rw [q11EdgeS001G002082F04U_exact]
  exact q11EdgeS001G002082F04AtU_exact

end Li2Lean.P0.Q11Data
end
