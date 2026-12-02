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
def q11EdgeS001G002082P00U : Rat := ((2694968072402574646959 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082P00LogArgument : Rat := ((7271565684612759237640045132470163487947681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082P00AtanArgument : Rat := ((2694968072402574646959 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082P00U_exact : q11EdgeS001G002082X - pinnedEdge 0 = q11EdgeS001G002082P00U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 32 - (8 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (2694968072402574646959 : Int) * 1251329154416355205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G002082X - pinnedEdge 0) = N3.frac (2694968072402574646959) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082P00U = N3.frac (2694968072402574646959) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2694968072402574646959 : Int) * 1251329154416355205000 = (2694968072402574646959 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X - pinnedEdge 0) = q11EdgeS001G002082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082P00LogArgument_exact : q11EdgeS001G002082P00U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082P00LogArgument := by
  have hBridge1 : q11EdgeS001G002082P00U = N3.frac (2694968072402574646959) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2694968072402574646959 : Int) * (2694968072402574646959 : Int) * (1565824652692350529045644796730592025000000 : Int) = (7262852911269248824464420132470163487947681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082P00U * q11EdgeS001G002082P00U) = N3.frac (7262852911269248824464420132470163487947681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00U ^ 2) = (q11EdgeS001G002082P00U * q11EdgeS001G002082P00U) := pow_two q11EdgeS001G002082P00U
  have hBridge8 : (q11EdgeS001G002082P00U ^ 2) = N3.frac (7262852911269248824464420132470163487947681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7262852911269248824464420132470163487947681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (7271565684612759237640045132470163487947681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082P00U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (7271565684612759237640045132470163487947681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082P00LogArgument = N3.frac (7271565684612759237640045132470163487947681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7271565684612759237640045132470163487947681 : Int) * 1565824652692350529045644796730592025000000 = (7271565684612759237640045132470163487947681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082P00U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082P00AtanArgument_exact : q11EdgeS001G002082P00U / q11EdgeS001G002082Y = q11EdgeS001G002082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G002082P00U = N3.frac (2694968072402574646959) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2694968072402574646959 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (2694968072402574646959 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082P00U / q11EdgeS001G002082Y) = N3.frac (2694968072402574646959) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082P00AtanArgument = N3.frac (2694968072402574646959) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2694968072402574646959 : Int) * 93342237725000000000 = (2694968072402574646959 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082P00U / q11EdgeS001G002082Y) = q11EdgeS001G002082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082P00LogK : Int := 2
def q11EdgeS001G002082P00LogDown : Rat := ((1276511231417 : Rat) / 1099511627776)
def q11EdgeS001G002082P00LogUp : Rat := ((638255615709 : Rat) / 549755813888)
def q11EdgeS001G002082P00LogY : Rat := ((176999603641 : Rat) / 2376022859193)
theorem q11EdgeS001G002082P00LogK_exact : logRed q11EdgeS001G002082P00LogArgument = q11EdgeS001G002082P00LogK := by
  have hBridge1 : q11EdgeS001G002082P00LogArgument = N3.frac (7271565684612759237640045132470163487947681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (672092956009120115676042101315556528562721 : Int) * 7271565684612759237640045132470163487947681 + (-3121146462589313727913358252537274031932199 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082P00LogArgument.num = (7271565684612759237640045132470163487947681 : Int) ∧ q11EdgeS001G002082P00LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (672092956009120115676042101315556528562721) (-3121146462589313727913358252537274031932199) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7271565684612759237640045132470163487947681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7271565684612759237640045132470163487947681 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7271565684612759237640045132470163487947681 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565824652692350529045644796730592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565824652692350529045644796730592025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565824652692350529045644796730592025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6263298610769402116182579186922368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7271565684612759237640045132470163487947681 : Int) * 1 * (6263298610769402116182579186922368100000000 : Int) = (7271565684612759237640045132470163487947681 : Int) * 1565824652692350529045644796730592025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082P00LogArgument / pow2z (2 : Int)) = N3.frac (7271565684612759237640045132470163487947681) (6263298610769402116182579186922368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6263298610769402116182579186922368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6263298610769402116182579186922368099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7271565684612759237640045132470163487947681 : Int) * 3 ≤ (4 : Int) * 6263298610769402116182579186922368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3238497389239330751810181350278981936156957 rfl
  have hBridge42 : (q11EdgeS001G002082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6263298610769402116182579186922368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6263298610769402116182579186922368099999999 rfl
  have hInt45 : (2 : Int) * 6263298610769402116182579186922368100000000 ≤ (7271565684612759237640045132470163487947681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9288099832299473480554977023565754263843043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G002082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G002082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7271565684612759237640045132470163487947681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G002082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G002082P00LogDown_exact : rdn (q11EdgeS001G002082P00LogArgument / pow2z q11EdgeS001G002082P00LogK) = q11EdgeS001G002082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P00LogArgument = N3.frac (7271565684612759237640045132470163487947681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6263298610769402116182579186922368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7271565684612759237640045132470163487947681 : Int) * 1 * (6263298610769402116182579186922368100000000 : Int) = (7271565684612759237640045132470163487947681 : Int) * 1565824652692350529045644796730592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P00LogArgument / pow2z q11EdgeS001G002082P00LogK) = N3.frac (7271565684612759237640045132470163487947681) (6263298610769402116182579186922368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6263298610769402116182579186922368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276511231417 : Int) * 6263298610769402116182579186922368100000000 ≤ (7271565684612759237640045132470163487947681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3043872443316971262988282673437896134387456 rfl
  have hInt18 : (7271565684612759237640045132470163487947681 : Int) * 1099511627776 < ((1276511231417 : Int)+1) * 6263298610769402116182579186922368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3219426167452430853194296513484471965612543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082P00LogArgument / pow2z q11EdgeS001G002082P00LogK)) = N3.frac (1276511231417) 1099511627776 := root129_rdn_cert (1276511231417 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P00LogDown = N3.frac (1276511231417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276511231417 : Int) * 1099511627776 = (1276511231417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082P00LogArgument / pow2z q11EdgeS001G002082P00LogK)) = q11EdgeS001G002082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P00LogUp_exact : rup (q11EdgeS001G002082P00LogArgument / pow2z q11EdgeS001G002082P00LogK) = q11EdgeS001G002082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P00LogArgument = N3.frac (7271565684612759237640045132470163487947681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6263298610769402116182579186922368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7271565684612759237640045132470163487947681 : Int) * 1 * (6263298610769402116182579186922368100000000 : Int) = (7271565684612759237640045132470163487947681 : Int) * 1565824652692350529045644796730592025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P00LogArgument / pow2z q11EdgeS001G002082P00LogK) = N3.frac (7271565684612759237640045132470163487947681) (6263298610769402116182579186922368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6263298610769402116182579186922368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276511231418 : Int)-1) * 6263298610769402116182579186922368100000000 < (7271565684612759237640045132470163487947681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3043872443316971262988282673437896134387455 rfl
  have hInt18 : (7271565684612759237640045132470163487947681 : Int) * 1099511627776 ≤ (1276511231418 : Int) * 6263298610769402116182579186922368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3219426167452430853194296513484471965612544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082P00LogArgument / pow2z q11EdgeS001G002082P00LogK)) = N3.frac (1276511231418) 1099511627776 := root129_rup_cert (1276511231418 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P00LogUp = N3.frac (638255615709) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276511231418 : Int) * 549755813888 = (638255615709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082P00LogArgument / pow2z q11EdgeS001G002082P00LogK)) = q11EdgeS001G002082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P00LogY_exact : logCoordinate q11EdgeS001G002082P00LogDown = q11EdgeS001G002082P00LogY := by
  have hBridge1 : q11EdgeS001G002082P00LogDown = N3.frac (1276511231417) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1276511231417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (176999603641 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082P00LogDown - (1 : Rat)) = N3.frac (176999603641) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1276511231417 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2376022859193 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082P00LogDown + (1 : Rat)) = N3.frac (2376022859193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176999603641 : Int) * 1099511627776 * (2376022859193 : Int) = (176999603641 : Int) * 1099511627776 * (2376022859193 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082P00LogDown - (1 : Rat)) / (q11EdgeS001G002082P00LogDown + (1 : Rat))) = N3.frac (176999603641) (2376022859193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082P00LogDown = ((q11EdgeS001G002082P00LogDown - (1 : Rat)) / (q11EdgeS001G002082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082P00LogDown = N3.frac (176999603641) (2376022859193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt23 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176999603641 : Int) * 2376022859193 = (176999603641 : Int) * 2376022859193 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082P00LogDown = q11EdgeS001G002082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082P00LogH0 : Rat := ((105330191073546966159919830347876061565163629983237692231688775127035847221011732790025856001325065560207082990531984182400028 : Rat) / 105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565)
def q11EdgeS001G002082P00LogH1 : Rat := ((6228370909422485139989497332123573897110448262713315204355604522610017493391931417435064216245296223 : Rat) / 18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685)
def q11EdgeS001G002082P00LogH2 : Rat := ((662369948098411435288430319080490891407225727734184005310336824794967537888 : Rat) / 3298717483412950799693070498985919528246555927232014768282450572578641639565)
def q11EdgeS001G002082P00LogH3 : Rat := ((117368841976476334157665665499820548095879182980765 : Rat) / 818035081409608032443353968465114968427509578393359)
def q11EdgeS001G002082P00LogH4 : Rat := ((2310455208840226135364284 : Rat) / 20700110300494821916907913)
def q11EdgeS001G002082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P00LogP1 : Rat := ((31328859689071100456881 : Rat) / 5645484627407678704611249)
def q11EdgeS001G002082P00LogP2 : Rat := ((981497449417504169195902342414986686940248161 : Rat) / 31871496678296416848442362407731752016656217340001)
def q11EdgeS001G002082P00LogP3 : Rat := ((30749195877982147814392061173014102308892767021152266089194620045841 : Rat) / 179930044549797316346894754490141065177084868758109896451770031231562271249)
def q11EdgeS001G002082P00LogP4 : Rat := ((963337243213066155199594791962828515590253038414664192137211225939829657586035496263881921 : Rat) / 1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001)
def q11EdgeS001G002082P00LogP5 : Rat := ((30180257325878710825845735047122168711949811710726463497940908601215746985079344515494321332822628142121735948401 : Rat) / 5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249)
def q11EdgeS001G002082P00LogP6 : Rat := ((945513047142514310179782471694869139403137168954961626083145441743782360117162263100704119197367235219079330006802296533941152941397281 : Rat) / 32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001)
theorem q11EdgeS001G002082P00LogH6_exact : hsum (q11EdgeS001G002082P00LogY ^ 2) 6 0 = q11EdgeS001G002082P00LogH6 := by
  have hBridge1 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt2 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge6 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge8 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082P00LogH5_exact : hsum (q11EdgeS001G002082P00LogY ^ 2) 5 1 = q11EdgeS001G002082P00LogH5 := by
  have hBridge1 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt2 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge6 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge8 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31328859689071100456881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5645484627407678704611249 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH6)) = q11EdgeS001G002082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 5 0 q11EdgeS001G002082P00LogH6 q11EdgeS001G002082P00LogH5 q11EdgeS001G002082P00LogH6_exact hBridge32
theorem q11EdgeS001G002082P00LogH4_exact : hsum (q11EdgeS001G002082P00LogY ^ 2) 4 2 = q11EdgeS001G002082P00LogH4 := by
  have hBridge1 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt2 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge6 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge8 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P00LogH4 = N3.frac (2310455208840226135364284) (20700110300494821916907913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62100330901484465750723739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31328859689071100456881 : Int) * (1 : Int) * (62100330901484465750723739 : Int) = (31328859689071100456881 : Int) * 5645484627407678704611249 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH5) = N3.frac (31328859689071100456881) (62100330901484465750723739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62100330901484465750723739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20700110300494821916907913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62100330901484465750723739 + (31328859689071100456881 : Int) * 9) * (20700110300494821916907913 : Int) = (2310455208840226135364284 : Int) * 9 * 62100330901484465750723739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH5)) = N3.frac (2310455208840226135364284) (20700110300494821916907913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20700110300494821916907913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20700110300494821916907913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2310455208840226135364284 : Int) * 20700110300494821916907913 = (2310455208840226135364284 : Int) * 20700110300494821916907913 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH5)) = q11EdgeS001G002082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 4 1 q11EdgeS001G002082P00LogH5 q11EdgeS001G002082P00LogH4 q11EdgeS001G002082P00LogH5_exact hBridge32
theorem q11EdgeS001G002082P00LogH3_exact : hsum (q11EdgeS001G002082P00LogY ^ 2) 3 3 = q11EdgeS001G002082P00LogH3 := by
  have hBridge1 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt2 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge6 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge8 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P00LogH3 = N3.frac (117368841976476334157665665499820548095879182980765) (818035081409608032443353968465114968427509578393359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P00LogH4 = N3.frac (2310455208840226135364284) (20700110300494821916907913) := rfl
  have hInt19 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20700110300494821916907913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116862154487086861777621995495016424061072796913337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31328859689071100456881 : Int) * (2310455208840226135364284 : Int) * (116862154487086861777621995495016424061072796913337 : Int) = (72383927055638911434810000686303433543769438204 : Int) * 5645484627407678704611249 * 20700110300494821916907913 := rfl
  have hBridge23 : ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH4) = N3.frac (72383927055638911434810000686303433543769438204) (116862154487086861777621995495016424061072796913337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116862154487086861777621995495016424061072796913337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (818035081409608032443353968465114968427509578393359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116862154487086861777621995495016424061072796913337 + (72383927055638911434810000686303433543769438204 : Int) * 7) * (818035081409608032443353968465114968427509578393359 : Int) = (117368841976476334157665665499820548095879182980765 : Int) * 7 * 116862154487086861777621995495016424061072796913337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH4)) = N3.frac (117368841976476334157665665499820548095879182980765) (818035081409608032443353968465114968427509578393359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (818035081409608032443353968465114968427509578393359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (818035081409608032443353968465114968427509578393359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117368841976476334157665665499820548095879182980765 : Int) * 818035081409608032443353968465114968427509578393359 = (117368841976476334157665665499820548095879182980765 : Int) * 818035081409608032443353968465114968427509578393359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH4)) = q11EdgeS001G002082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 3 2 q11EdgeS001G002082P00LogH4 q11EdgeS001G002082P00LogH3 q11EdgeS001G002082P00LogH4_exact hBridge32
theorem q11EdgeS001G002082P00LogH2_exact : hsum (q11EdgeS001G002082P00LogY ^ 2) 2 4 = q11EdgeS001G002082P00LogH2 := by
  have hBridge1 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt2 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge6 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge8 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P00LogH2 = N3.frac (662369948098411435288430319080490891407225727734184005310336824794967537888) (3298717483412950799693070498985919528246555927232014768282450572578641639565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P00LogH3 = N3.frac (117368841976476334157665665499820548095879182980765) (818035081409608032443353968465114968427509578393359) := rfl
  have hInt19 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (818035081409608032443353968465114968427509578393359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (659743496682590159938614099797183905649311185446402953656490114515728327913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31328859689071100456881 : Int) * (117368841976476334157665665499820548095879182980765 : Int) * (659743496682590159938614099797183905649311185446402953656490114515728327913 : Int) = (525290283164255069963243856661397151582908457556210330769342055847841995 : Int) * 5645484627407678704611249 * 818035081409608032443353968465114968427509578393359 := rfl
  have hBridge23 : ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH3) = N3.frac (525290283164255069963243856661397151582908457556210330769342055847841995) (659743496682590159938614099797183905649311185446402953656490114515728327913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (659743496682590159938614099797183905649311185446402953656490114515728327913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3298717483412950799693070498985919528246555927232014768282450572578641639565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 659743496682590159938614099797183905649311185446402953656490114515728327913 + (525290283164255069963243856661397151582908457556210330769342055847841995 : Int) * 5) * (3298717483412950799693070498985919528246555927232014768282450572578641639565 : Int) = (662369948098411435288430319080490891407225727734184005310336824794967537888 : Int) * 5 * 659743496682590159938614099797183905649311185446402953656490114515728327913 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH3)) = N3.frac (662369948098411435288430319080490891407225727734184005310336824794967537888) (3298717483412950799693070498985919528246555927232014768282450572578641639565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3298717483412950799693070498985919528246555927232014768282450572578641639565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3298717483412950799693070498985919528246555927232014768282450572578641639565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (662369948098411435288430319080490891407225727734184005310336824794967537888 : Int) * 3298717483412950799693070498985919528246555927232014768282450572578641639565 = (662369948098411435288430319080490891407225727734184005310336824794967537888 : Int) * 3298717483412950799693070498985919528246555927232014768282450572578641639565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH3)) = q11EdgeS001G002082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 2 3 q11EdgeS001G002082P00LogH3 q11EdgeS001G002082P00LogH2 q11EdgeS001G002082P00LogH3_exact hBridge32
theorem q11EdgeS001G002082P00LogH1_exact : hsum (q11EdgeS001G002082P00LogY ^ 2) 1 5 = q11EdgeS001G002082P00LogH1 := by
  have hBridge1 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt2 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge6 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge8 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P00LogH1 = N3.frac (6228370909422485139989497332123573897110448262713315204355604522610017493391931417435064216245296223) (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P00LogH2 = N3.frac (662369948098411435288430319080490891407225727734184005310336824794967537888) (3298717483412950799693070498985919528246555927232014768282450572578641639565) := rfl
  have hInt19 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3298717483412950799693070498985919528246555927232014768282450572578641639565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31328859689071100456881 : Int) * (662369948098411435288430319080490891407225727734184005310336824794967537888 : Int) * (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 : Int) = (20751295166232439025878378021725520995839466099127979297542171481030601666237864437925400477807328 : Int) * 5645484627407678704611249 * 3298717483412950799693070498985919528246555927232014768282450572578641639565 := rfl
  have hBridge23 : ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH2) = N3.frac (20751295166232439025878378021725520995839466099127979297542171481030601666237864437925400477807328) (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 + (20751295166232439025878378021725520995839466099127979297542171481030601666237864437925400477807328 : Int) * 3) * (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 : Int) = (6228370909422485139989497332123573897110448262713315204355604522610017493391931417435064216245296223 : Int) * 3 * 18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH2)) = N3.frac (6228370909422485139989497332123573897110448262713315204355604522610017493391931417435064216245296223) (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6228370909422485139989497332123573897110448262713315204355604522610017493391931417435064216245296223 : Int) * 18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 = (6228370909422485139989497332123573897110448262713315204355604522610017493391931417435064216245296223 : Int) * 18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH2)) = q11EdgeS001G002082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 1 4 q11EdgeS001G002082P00LogH2 q11EdgeS001G002082P00LogH1 q11EdgeS001G002082P00LogH2_exact hBridge32
theorem q11EdgeS001G002082P00LogH0_exact : hsum (q11EdgeS001G002082P00LogY ^ 2) 0 6 = q11EdgeS001G002082P00LogH0 := by
  have hBridge1 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt2 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge6 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge8 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P00LogH0 = N3.frac (105330191073546966159919830347876061565163629983237692231688775127035847221011732790025856001325065560207082990531984182400028) (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P00LogH1 = N3.frac (6228370909422485139989497332123573897110448262713315204355604522610017493391931417435064216245296223) (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685) := rfl
  have hInt19 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31328859689071100456881 : Int) * (6228370909422485139989497332123573897110448262713315204355604522610017493391931417435064216245296223 : Int) * (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 : Int) = (195127758312789204989702753013046965535651672860474381026484725177374913479061826199901583821632290771533269390822483660463 : Int) * 5645484627407678704611249 * 18622858842768758102890856862305545128343826389842561675174187053386960675177080658991416447302466685 := rfl
  have hBridge23 : ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH1) = N3.frac (195127758312789204989702753013046965535651672860474381026484725177374913479061826199901583821632290771533269390822483660463) (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 + (195127758312789204989702753013046965535651672860474381026484725177374913479061826199901583821632290771533269390822483660463 : Int) * 1) * (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 : Int) = (105330191073546966159919830347876061565163629983237692231688775127035847221011732790025856001325065560207082990531984182400028 : Int) * 1 * 105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH1)) = N3.frac (105330191073546966159919830347876061565163629983237692231688775127035847221011732790025856001325065560207082990531984182400028) (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105330191073546966159919830347876061565163629983237692231688775127035847221011732790025856001325065560207082990531984182400028 : Int) * 105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 = (105330191073546966159919830347876061565163629983237692231688775127035847221011732790025856001325065560207082990531984182400028 : Int) * 105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P00LogY ^ 2) * q11EdgeS001G002082P00LogH1)) = q11EdgeS001G002082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 0 5 q11EdgeS001G002082P00LogH1 q11EdgeS001G002082P00LogH0 q11EdgeS001G002082P00LogH1_exact hBridge32
theorem q11EdgeS001G002082P00LogP0_exact : (q11EdgeS001G002082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P00LogP0 := by
  have hBridge1 : q11EdgeS001G002082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082P00LogP1_exact : (q11EdgeS001G002082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P00LogP1 := by
  have hBridge1 : q11EdgeS001G002082P00LogP1 = N3.frac (31328859689071100456881) (5645484627407678704611249) := rfl
  have hBridge2 : q11EdgeS001G002082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt4 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge8 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge10 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31328859689071100456881 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 1 * 5645484627407678704611249 := rfl
  have hBridge15 : (q11EdgeS001G002082P00LogP0 * (q11EdgeS001G002082P00LogY ^ 2)) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31328859689071100456881 : Int) * 5645484627407678704611249 = (31328859689071100456881 : Int) * 5645484627407678704611249 := rfl
  have hBridge19 : (q11EdgeS001G002082P00LogP0 * (q11EdgeS001G002082P00LogY ^ 2)) = q11EdgeS001G002082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 0 q11EdgeS001G002082P00LogP0 q11EdgeS001G002082P00LogP1 q11EdgeS001G002082P00LogP0_exact hBridge19
theorem q11EdgeS001G002082P00LogP2_exact : (q11EdgeS001G002082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P00LogP2 := by
  have hBridge1 : q11EdgeS001G002082P00LogP2 = N3.frac (981497449417504169195902342414986686940248161) (31871496678296416848442362407731752016656217340001) := rfl
  have hBridge2 : q11EdgeS001G002082P00LogP1 = N3.frac (31328859689071100456881) (5645484627407678704611249) := rfl
  have hBridge3 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt4 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge8 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge10 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge9.trans hBridge8
  have hInt11 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31871496678296416848442362407731752016656217340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31328859689071100456881 : Int) * (31328859689071100456881 : Int) * (31871496678296416848442362407731752016656217340001 : Int) = (981497449417504169195902342414986686940248161 : Int) * 5645484627407678704611249 * 5645484627407678704611249 := rfl
  have hBridge15 : (q11EdgeS001G002082P00LogP1 * (q11EdgeS001G002082P00LogY ^ 2)) = N3.frac (981497449417504169195902342414986686940248161) (31871496678296416848442362407731752016656217340001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31871496678296416848442362407731752016656217340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31871496678296416848442362407731752016656217340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (981497449417504169195902342414986686940248161 : Int) * 31871496678296416848442362407731752016656217340001 = (981497449417504169195902342414986686940248161 : Int) * 31871496678296416848442362407731752016656217340001 := rfl
  have hBridge19 : (q11EdgeS001G002082P00LogP1 * (q11EdgeS001G002082P00LogY ^ 2)) = q11EdgeS001G002082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 1 q11EdgeS001G002082P00LogP1 q11EdgeS001G002082P00LogP2 q11EdgeS001G002082P00LogP1_exact hBridge19
theorem q11EdgeS001G002082P00LogP3_exact : (q11EdgeS001G002082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P00LogP3 := by
  have hBridge1 : q11EdgeS001G002082P00LogP3 = N3.frac (30749195877982147814392061173014102308892767021152266089194620045841) (179930044549797316346894754490141065177084868758109896451770031231562271249) := rfl
  have hBridge2 : q11EdgeS001G002082P00LogP2 = N3.frac (981497449417504169195902342414986686940248161) (31871496678296416848442362407731752016656217340001) := rfl
  have hBridge3 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt4 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge8 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge10 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge9.trans hBridge8
  have hInt11 : (31871496678296416848442362407731752016656217340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179930044549797316346894754490141065177084868758109896451770031231562271249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (981497449417504169195902342414986686940248161 : Int) * (31328859689071100456881 : Int) * (179930044549797316346894754490141065177084868758109896451770031231562271249 : Int) = (30749195877982147814392061173014102308892767021152266089194620045841 : Int) * 31871496678296416848442362407731752016656217340001 * 5645484627407678704611249 := rfl
  have hBridge15 : (q11EdgeS001G002082P00LogP2 * (q11EdgeS001G002082P00LogY ^ 2)) = N3.frac (30749195877982147814392061173014102308892767021152266089194620045841) (179930044549797316346894754490141065177084868758109896451770031231562271249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179930044549797316346894754490141065177084868758109896451770031231562271249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179930044549797316346894754490141065177084868758109896451770031231562271249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30749195877982147814392061173014102308892767021152266089194620045841 : Int) * 179930044549797316346894754490141065177084868758109896451770031231562271249 = (30749195877982147814392061173014102308892767021152266089194620045841 : Int) * 179930044549797316346894754490141065177084868758109896451770031231562271249 := rfl
  have hBridge19 : (q11EdgeS001G002082P00LogP2 * (q11EdgeS001G002082P00LogY ^ 2)) = q11EdgeS001G002082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 2 q11EdgeS001G002082P00LogP2 q11EdgeS001G002082P00LogP3 q11EdgeS001G002082P00LogP2_exact hBridge19
theorem q11EdgeS001G002082P00LogP4_exact : (q11EdgeS001G002082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P00LogP4 := by
  have hBridge1 : q11EdgeS001G002082P00LogP4 = N3.frac (963337243213066155199594791962828515590253038414664192137211225939829657586035496263881921) (1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001) := rfl
  have hBridge2 : q11EdgeS001G002082P00LogP3 = N3.frac (30749195877982147814392061173014102308892767021152266089194620045841) (179930044549797316346894754490141065177084868758109896451770031231562271249) := rfl
  have hBridge3 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt4 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge8 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge10 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge9.trans hBridge8
  have hInt11 : (179930044549797316346894754490141065177084868758109896451770031231562271249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30749195877982147814392061173014102308892767021152266089194620045841 : Int) * (31328859689071100456881 : Int) * (1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001 : Int) = (963337243213066155199594791962828515590253038414664192137211225939829657586035496263881921 : Int) * 179930044549797316346894754490141065177084868758109896451770031231562271249 * 5645484627407678704611249 := rfl
  have hBridge15 : (q11EdgeS001G002082P00LogP3 * (q11EdgeS001G002082P00LogY ^ 2)) = N3.frac (963337243213066155199594791962828515590253038414664192137211225939829657586035496263881921) (1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (963337243213066155199594791962828515590253038414664192137211225939829657586035496263881921 : Int) * 1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001 = (963337243213066155199594791962828515590253038414664192137211225939829657586035496263881921 : Int) * 1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001 := rfl
  have hBridge19 : (q11EdgeS001G002082P00LogP3 * (q11EdgeS001G002082P00LogY ^ 2)) = q11EdgeS001G002082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 3 q11EdgeS001G002082P00LogP3 q11EdgeS001G002082P00LogP4 q11EdgeS001G002082P00LogP3_exact hBridge19
theorem q11EdgeS001G002082P00LogP5_exact : (q11EdgeS001G002082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P00LogP5 := by
  have hBridge1 : q11EdgeS001G002082P00LogP5 = N3.frac (30180257325878710825845735047122168711949811710726463497940908601215746985079344515494321332822628142121735948401) (5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249) := rfl
  have hBridge2 : q11EdgeS001G002082P00LogP4 = N3.frac (963337243213066155199594791962828515590253038414664192137211225939829657586035496263881921) (1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001) := rfl
  have hBridge3 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt4 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge8 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge10 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge9.trans hBridge8
  have hInt11 : (1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (963337243213066155199594791962828515590253038414664192137211225939829657586035496263881921 : Int) * (31328859689071100456881 : Int) * (5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249 : Int) = (30180257325878710825845735047122168711949811710726463497940908601215746985079344515494321332822628142121735948401 : Int) * 1015792300514659532884955828853029734273299621264139727736773839275652400464204399581349988034680001 * 5645484627407678704611249 := rfl
  have hBridge15 : (q11EdgeS001G002082P00LogP4 * (q11EdgeS001G002082P00LogY ^ 2)) = N3.frac (30180257325878710825845735047122168711949811710726463497940908601215746985079344515494321332822628142121735948401) (5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30180257325878710825845735047122168711949811710726463497940908601215746985079344515494321332822628142121735948401 : Int) * 5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249 = (30180257325878710825845735047122168711949811710726463497940908601215746985079344515494321332822628142121735948401 : Int) * 5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249 := rfl
  have hBridge19 : (q11EdgeS001G002082P00LogP4 * (q11EdgeS001G002082P00LogY ^ 2)) = q11EdgeS001G002082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 4 q11EdgeS001G002082P00LogP4 q11EdgeS001G002082P00LogP5 q11EdgeS001G002082P00LogP4_exact hBridge19
theorem q11EdgeS001G002082P00LogP6_exact : (q11EdgeS001G002082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P00LogP6 := by
  have hBridge1 : q11EdgeS001G002082P00LogP6 = N3.frac (945513047142514310179782471694869139403137168954961626083145441743782360117162263100704119197367235219079330006802296533941152941397281) (32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001) := rfl
  have hBridge2 : q11EdgeS001G002082P00LogP5 = N3.frac (30180257325878710825845735047122168711949811710726463497940908601215746985079344515494321332822628142121735948401) (5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249) := rfl
  have hBridge3 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hInt4 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge8 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge10 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge9.trans hBridge8
  have hInt11 : (5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30180257325878710825845735047122168711949811710726463497940908601215746985079344515494321332822628142121735948401 : Int) * (31328859689071100456881 : Int) * (32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001 : Int) = (945513047142514310179782471694869139403137168954961626083145441743782360117162263100704119197367235219079330006802296533941152941397281 : Int) * 5734639817194591470268916050628891705434253362384211882763397658283189398592691143481415695500187269241939075698608819931249 * 5645484627407678704611249 := rfl
  have hBridge15 : (q11EdgeS001G002082P00LogP5 * (q11EdgeS001G002082P00LogY ^ 2)) = N3.frac (945513047142514310179782471694869139403137168954961626083145441743782360117162263100704119197367235219079330006802296533941152941397281) (32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (945513047142514310179782471694869139403137168954961626083145441743782360117162263100704119197367235219079330006802296533941152941397281 : Int) * 32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001 = (945513047142514310179782471694869139403137168954961626083145441743782360117162263100704119197367235219079330006802296533941152941397281 : Int) * 32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001 := rfl
  have hBridge19 : (q11EdgeS001G002082P00LogP5 * (q11EdgeS001G002082P00LogY ^ 2)) = q11EdgeS001G002082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00LogY ^ 2) 5 q11EdgeS001G002082P00LogP5 q11EdgeS001G002082P00LogP6 q11EdgeS001G002082P00LogP5_exact hBridge19
def q11EdgeS001G002082P00LogPositive : QI := ⟨((422091246909 : Rat) / 274877906944), ((844182493819 : Rat) / 549755813888)⟩
theorem q11EdgeS001G002082P00LogPositive_exact : logPos q11EdgeS001G002082P00LogArgument q11EdgeS001G002082P00LogK = q11EdgeS001G002082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082P00LogArgument q11EdgeS001G002082P00LogK q11EdgeS001G002082P00LogDown q11EdgeS001G002082P00LogUp q11EdgeS001G002082P00LogY q11EdgeS001G002082P00LogH0 q11EdgeS001G002082P00LogP6 q11EdgeS001G002082P00LogPositive
    q11EdgeS001G002082P00LogDown_exact q11EdgeS001G002082P00LogUp_exact q11EdgeS001G002082P00LogY_exact q11EdgeS001G002082P00LogH0_exact q11EdgeS001G002082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P00LogDown = N3.frac (1276511231417) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082P00LogUp = N3.frac (638255615709) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G002082P00LogY = N3.frac (176999603641) (2376022859193) := rfl
  have hBridge7 : q11EdgeS001G002082P00LogH0 = N3.frac (105330191073546966159919830347876061565163629983237692231688775127035847221011732790025856001325065560207082990531984182400028) (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565) := rfl
  have hBridge8 : q11EdgeS001G002082P00LogP6 = N3.frac (945513047142514310179782471694869139403137168954961626083145441743782360117162263100704119197367235219079330006802296533941152941397281) (32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1276511231417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276511231416 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2376022859193 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376022859192 rfl
  have hInt15 : (0 : Int) * 2376022859193 ≤ (176999603641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176999603641 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G002082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176999603641 : Int) * (105330191073546966159919830347876061565163629983237692231688775127035847221011732790025856001325065560207082990531984182400028 : Int) * (249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045 : Int) = (18643402071448609290303849791910026043226076600341854998900457937554124381317708030845179590376277774954993311204954156018086404107301948 : Int) * 2376022859193 * 105135063315234176954930127594863014599627978310377217850662290401858472307532670963825954417503433269435549721141161698739565 := rfl
  have hBridge21 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0) = N3.frac (18643402071448609290303849791910026043226076600341854998900457937554124381317708030845179590376277774954993311204954156018086404107301948) (249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18643402071448609290303849791910026043226076600341854998900457937554124381317708030845179590376277774954993311204954156018086404107301948 : Int) * (249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045 : Int) = (37286804142897218580607699583820052086452153200683709997800915875108248762635416061690359180752555549909986622409908312036172808214603896 : Int) * 1 * 249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0)) = N3.frac (37286804142897218580607699583820052086452153200683709997800915875108248762635416061690359180752555549909986622409908312036172808214603896) (249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76923314595980321529719591684415310641916867446523593868521137320598700645762815328321908350215896578712257123503309972639968581782869227246865472031223442719193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176999603641 : Int) * (945513047142514310179782471694869139403137168954961626083145441743782360117162263100704119197367235219079330006802296533941152941397281 : Int) * (76923314595980321529719591684415310641916867446523593868521137320598700645762815328321908350215896578712257123503309972639968581782869227246865472031223442719193 : Int) = (167355434581619180541992028941591139167718054216983057997081590499205333616905246890507188765950019684497057212139844320356132174245880037715100121 : Int) * 2376022859193 * 32374820931692046945034473939808024873692479339021773845690907542055913987377182859316132555089985771715123835667732131173110182803362903995452020001 := rfl
  have hBridge31 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) = N3.frac (167355434581619180541992028941591139167718054216983057997081590499205333616905246890507188765950019684497057212139844320356132174245880037715100121) (76923314595980321529719591684415310641916867446523593868521137320598700645762815328321908350215896578712257123503309972639968581782869227246865472031223442719193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2376022859193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (176999603641 : Int) * (176999603641 : Int) * (5645484627407678704611249 : Int) = (31328859689071100456881 : Int) * 2376022859193 * 2376022859193 := rfl
  have hBridge36 : (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) = N3.frac (31328859689071100456881) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G002082P00LogY ^ 2) = (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogY) := pow_two q11EdgeS001G002082P00LogY
  have hBridge38 : (q11EdgeS001G002082P00LogY ^ 2) = N3.frac (31328859689071100456881) (5645484627407678704611249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5645484627407678704611249 - (31328859689071100456881 : Int) * 1) * (5645484627407678704611249 : Int) = (5614155767718607604154368 : Int) * 1 * 5645484627407678704611249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2)) = N3.frac (5614155767718607604154368) (5645484627407678704611249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76923314595980321529719591684415310641916867446523593868521137320598700645762815328321908350215896578712257123503309972639968581782869227246865472031223442719193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5645484627407678704611249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76496438979652172700783372568699442689098326420730072264633281454179268570086985480373157475497732780456331024959854473327718122732148919990624909465092909694976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5614155767718607604154368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (167355434581619180541992028941591139167718054216983057997081590499205333616905246890507188765950019684497057212139844320356132174245880037715100121 : Int) * 5645484627407678704611249 * (76496438979652172700783372568699442689098326420730072264633281454179268570086985480373157475497732780456331024959854473327718122732148919990624909465092909694976 : Int) = (167355434581619180541992028941591139167718054216983057997081590499205333616905246890507188765950019684497057212139844320356132174245880037715100121 : Int) * 76923314595980321529719591684415310641916867446523593868521137320598700645762815328321908350215896578712257123503309972639968581782869227246865472031223442719193 * (5614155767718607604154368 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2))) = N3.frac (167355434581619180541992028941591139167718054216983057997081590499205333616905246890507188765950019684497057212139844320356132174245880037715100121) (76496438979652172700783372568699442689098326420730072264633281454179268570086985480373157475497732780456331024959854473327718122732148919990624909465092909694976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76496438979652172700783372568699442689098326420730072264633281454179268570086985480373157475497732780456331024959854473327718122732148919990624909465092909694976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38248219489826086350391686284349721344549163210365036132316640727089634285043492740186578737748866390228165512479927236663859061366074459995312454732546454847488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (167355434581619180541992028941591139167718054216983057997081590499205333616905246890507188765950019684497057212139844320356132174245880037715100121 : Int) * (38248219489826086350391686284349721344549163210365036132316640727089634285043492740186578737748866390228165512479927236663859061366074459995312454732546454847488 : Int) = (167355434581619180541992028941591139167718054216983057997081590499205333616905246890507188765950019684497057212139844320356132174245880037715100121 : Int) * 1 * 76496438979652172700783372568699442689098326420730072264633281454179268570086985480373157475497732780456331024959854473327718122732148919990624909465092909694976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2)))) = N3.frac (167355434581619180541992028941591139167718054216983057997081590499205333616905246890507188765950019684497057212139844320356132174245880037715100121) (38248219489826086350391686284349721344549163210365036132316640727089634285043492740186578737748866390228165512479927236663859061366074459995312454732546454847488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G002082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G002082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G002082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G002082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((638255615709 : Int) * 1099511627776 - (1276511231417 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G002082P00LogUp - q11EdgeS001G002082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276511231417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1276511231417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1276511231417 : Int) = (1 : Int) * 1099511627776 * (1276511231417 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G002082P00LogUp - q11EdgeS001G002082P00LogDown) / q11EdgeS001G002082P00LogDown) = N3.frac (1) (1276511231417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38248219489826086350391686284349721344549163210365036132316640727089634285043492740186578737748866390228165512479927236663859061366074459995312454732546454847488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((37286804142897218580607699583820052086452153200683709997800915875108248762635416061690359180752555549909986622409908312036172808214603896 : Int) * 38248219489826086350391686284349721344549163210365036132316640727089634285043492740186578737748866390228165512479927236663859061366074459995312454732546454847488 - (167355434581619180541992028941591139167718054216983057997081590499205333616905246890507188765950019684497057212139844320356132174245880037715100121 : Int) * 249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045) * (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 : Int) = (314000889807951534612516217286338764955099781428658288456680966681941956878989347007069273665743448476476905679478702540087817533682542411284190745956071406819937 : Int) * 249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045 * 38248219489826086350391686284349721344549163210365036132316640727089634285043492740186578737748866390228165512479927236663859061366074459995312454732546454847488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2))))) = N3.frac (314000889807951534612516217286338764955099781428658288456680966681941956878989347007069273665743448476476905679478702540087817533682542411284190745956071406819937) (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G002082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((314000889807951534612516217286338764955099781428658288456680966681941956878989347007069273665743448476476905679478702540087817533682542411284190745956071406819937 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840) * (200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000 : Int) = (308063687791552610791441897641528131893969769374615889673876249628749381268816757138231540342756873357657521288942406049678294162363342414111034797931549351908463046227621044881 : Int) * 2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2))))) + ((q11EdgeS001G002082P00LogK : Rat) * L2.lo)) = N3.frac (308063687791552610791441897641528131893969769374615889673876249628749381268816757138231540342756873357657521288942406049678294162363342414111034797931549351908463046227621044881) (200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38248219489826086350391686284349721344549163210365036132316640727089634285043492740186578737748866390228165512479927236663859061366074459995312454732546454847488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((37286804142897218580607699583820052086452153200683709997800915875108248762635416061690359180752555549909986622409908312036172808214603896 : Int) * 38248219489826086350391686284349721344549163210365036132316640727089634285043492740186578737748866390228165512479927236663859061366074459995312454732546454847488 + (167355434581619180541992028941591139167718054216983057997081590499205333616905246890507188765950019684497057212139844320356132174245880037715100121 : Int) * 249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045) * (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 : Int) = (314000889807969943710320195396198384078283356453966737442644834818321635853944259593767133242901404267241160181643997216381152916557781585823357792760220067833247 : Int) * 249803313739699794602805192065482728288175371179140666339899253329289848333074789254729835289498596361738134785663536858200722135573071045 * 38248219489826086350391686284349721344549163210365036132316640727089634285043492740186578737748866390228165512479927236663859061366074459995312454732546454847488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2))))) = N3.frac (314000889807969943710320195396198384078283356453966737442644834818321635853944259593767133242901404267241160181643997216381152916557781585823357792760220067833247) (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276511231417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((314000889807969943710320195396198384078283356453966737442644834818321635853944259593767133242901404267241160181643997216381152916557781585823357792760220067833247 : Int) * 1276511231417 + (1 : Int) * 2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840) * (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 : Int) = (314000889809617913599002852278902203254905815858946808788913614521587195374687866404640000573417101197878774000951368543798186942233039479162293526555895527908767 : Int) * 2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 * 1276511231417 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2))))) + ((q11EdgeS001G002082P00LogUp - q11EdgeS001G002082P00LogDown) / q11EdgeS001G002082P00LogDown)) = N3.frac (314000889809617913599002852278902203254905815858946808788913614521587195374687866404640000573417101197878774000951368543798186942233039479162293526555895527908767) (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G002082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((314000889809617913599002852278902203254905815858946808788913614521587195374687866404640000573417101197878774000951368543798186942233039479162293526555895527908767 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840) * (200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000 : Int) = (308063687791711529075924275565154488762556225665964059923827903661722231350284705086453756632184481554185230485283447739230169049345620195016865875254518055339431747592193580399 : Int) * 2103652071940434749271542745639234673950203976570076987277415239989929885677392100710261830576187651462549103186395998016512248375134095299742185010290055016611840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2))))) + ((q11EdgeS001G002082P00LogUp - q11EdgeS001G002082P00LogDown) / q11EdgeS001G002082P00LogDown)) + ((q11EdgeS001G002082P00LogK : Rat) * L2.hi)) = N3.frac (308063687791711529075924275565154488762556225665964059923827903661722231350284705086453756632184481554185230485283447739230169049345620195016865875254518055339431747592193580399) (200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688364987636 : Int) * 200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000 ≤ (308063687791552610791441897641528131893969769374615889673876249628749381268816757138231540342756873357657521288942406049678294162363342414111034797931549351908463046227621044881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147821504856434236901239991116534308012382025038154549822818906135204186462981529008269396699707097849553919381390281739387250665098599047469936483861315884075151269182262214656 rfl
  have hInt114 : (308063687791552610791441897641528131893969769374615889673876249628749381268816757138231540342756873357657521288942406049678294162363342414111034797931549351908463046227621044881 : Int) * 1099511627776 < ((1688364987636 : Int)+1) * 200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52798390310004318746757173193848027073506263132667306416253439597478030722743883428240863937212653457222995519045737968913554271800023017095930464294092499924848730817737785343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2))))) + ((q11EdgeS001G002082P00LogK : Rat) * L2.lo))) = N3.frac (1688364987636) 1099511627776 := root129_rdn_cert (1688364987636 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688364987638 : Int)-1) * 200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000 < (308063687791711529075924275565154488762556225665964059923827903661722231350284705086453756632184481554185230485283447739230169049345620195016865875254518055339431747592193580399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121934111344584473646865476202324650014196513950852604681320129891359629397504514326651363541328596100080535795613471009666721076167396580369109117794500385945132215002017562623 rfl
  have hInt118 : (308063687791711529075924275565154488762556225665964059923827903661722231350284705086453756632184481554185230485283447739230169049345620195016865875254518055339431747592193580399 : Int) * 1099511627776 ≤ (1688364987638 : Int) * 200619895166438555647997164310382335085888288170821856239072345732682217185725412436510260636919751306776914900436019708300804936898622064565866948155408384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78685783821854082001131688108057685071691774219969251557752215841322587788220898109858897095591155206696379104822548698634083860731225484196757830360907998054867784997982437376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2))))) + ((q11EdgeS001G002082P00LogUp - q11EdgeS001G002082P00LogDown) / q11EdgeS001G002082P00LogDown)) + ((q11EdgeS001G002082P00LogK : Rat) * L2.hi))) = N3.frac (1688364987638) 1099511627776 := root129_rup_cert (1688364987638 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G002082P00LogPositive.lo = N3.frac (422091246909) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G002082P00LogPositive.hi = N3.frac (844182493819) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688364987636 : Int) * 274877906944 = (422091246909 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2))))) + ((q11EdgeS001G002082P00LogK : Rat) * L2.lo))) = q11EdgeS001G002082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688364987638 : Int) * 549755813888 = (844182493819 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G002082P00LogY * q11EdgeS001G002082P00LogP6) / ((1 : Rat) - (q11EdgeS001G002082P00LogY ^ 2))))) + ((q11EdgeS001G002082P00LogUp - q11EdgeS001G002082P00LogDown) / q11EdgeS001G002082P00LogDown)) + ((q11EdgeS001G002082P00LogK : Rat) * L2.hi))) = q11EdgeS001G002082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G002082P00LogValue : QI := ⟨((422091246909 : Rat) / 274877906944), ((844182493819 : Rat) / 549755813888)⟩
theorem q11EdgeS001G002082P00LogValue_exact : logI q11EdgeS001G002082P00LogArgument = q11EdgeS001G002082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082P00LogArgument q11EdgeS001G002082P00LogK q11EdgeS001G002082P00LogPositive q11EdgeS001G002082P00LogValue q11EdgeS001G002082P00LogK_exact q11EdgeS001G002082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P00LogArgument = N3.frac (7271565684612759237640045132470163487947681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (7271565684612759237640045132470163487947681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7271565684612759237640045132470163487947680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P00LogPositive.lo = N3.frac (422091246909) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G002082P00LogPositive.hi = N3.frac (844182493819) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G002082P00LogValue.lo = N3.frac (422091246909) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G002082P00LogValue.hi = N3.frac (844182493819) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (422091246909 : Int) * 274877906944 = (422091246909 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G002082P00LogPositive.lo = q11EdgeS001G002082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844182493819 : Int) * 549755813888 = (844182493819 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G002082P00LogPositive.hi = q11EdgeS001G002082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082P00AtanMagnitude : Rat := ((2694968072402574646959 : Rat) / 93342237725000000000)
def q11EdgeS001G002082P00AtanReduced : Rat := ((93342237725000000000 : Rat) / 2694968072402574646959)
def q11EdgeS001G002082P00AtanRatio : Rat := ((93342237725000000000 : Rat) / 2694968072402574646959)
def q11EdgeS001G002082P00AtanDown : Rat := ((9520602191 : Rat) / 274877906944)
def q11EdgeS001G002082P00AtanUp : Rat := ((38082408765 : Rat) / 1099511627776)
def q11EdgeS001G002082P00AtanIndex : Nat := 0
theorem q11EdgeS001G002082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082P00AtanArgument = q11EdgeS001G002082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082P00AtanArgument = N3.frac (2694968072402574646959) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (2694968072402574646959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694968072402574646959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082P00AtanMagnitude = N3.frac (2694968072402574646959) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2694968072402574646959 : Int) * 93342237725000000000 = (2694968072402574646959 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082P00AtanArgument = q11EdgeS001G002082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082P00AtanMagnitude = q11EdgeS001G002082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G002082P00AtanMagnitude = N3.frac (2694968072402574646959) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (2694968072402574646959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2601625834677574646958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (2694968072402574646959 : Int) = (93342237725000000000 : Int) * 1 * (2694968072402574646959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082P00AtanMagnitude) = N3.frac (93342237725000000000) (2694968072402574646959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082P00AtanReduced = N3.frac (93342237725000000000) (2694968072402574646959) := rfl
  have hInt14 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 2694968072402574646959 = (93342237725000000000 : Int) * 2694968072402574646959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082P00AtanMagnitude) = q11EdgeS001G002082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082P00AtanIndex_exact : atIdx q11EdgeS001G002082P00AtanReduced = q11EdgeS001G002082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G002082P00AtanReduced = N3.frac (93342237725000000000) (2694968072402574646959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2694968072402574646959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2694968072402574646958 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 2694968072402574646959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1948230170602574646958 rfl
  have hBridge13 : q11EdgeS001G002082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082P00AtanIndex]
theorem q11EdgeS001G002082P00AtanRatio_exact : (q11EdgeS001G002082P00AtanReduced - (q11EdgeS001G002082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082P00AtanReduced * ((q11EdgeS001G002082P00AtanIndex : Rat) / 4)) = q11EdgeS001G002082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G002082P00AtanReduced = N3.frac (93342237725000000000) (2694968072402574646959) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 2694968072402574646959) * (2694968072402574646959 : Int) = (93342237725000000000 : Int) * 2694968072402574646959 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082P00AtanReduced - ((q11EdgeS001G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (2694968072402574646959) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2694968072402574646959 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082P00AtanReduced * ((q11EdgeS001G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082P00AtanReduced * ((q11EdgeS001G002082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (2694968072402574646959 : Int) = (93342237725000000000 : Int) * 2694968072402574646959 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P00AtanReduced - ((q11EdgeS001G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P00AtanReduced * ((q11EdgeS001G002082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (2694968072402574646959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082P00AtanRatio = N3.frac (93342237725000000000) (2694968072402574646959) := rfl
  have hInt35 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2694968072402574646959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 2694968072402574646959 = (93342237725000000000 : Int) * 2694968072402574646959 := rfl
  have hBridge38 : ((q11EdgeS001G002082P00AtanReduced - ((q11EdgeS001G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P00AtanReduced * ((q11EdgeS001G002082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082P00AtanDown_exact : rdn q11EdgeS001G002082P00AtanRatio = q11EdgeS001G002082P00AtanDown := by
  have hBridge1 : q11EdgeS001G002082P00AtanRatio = N3.frac (93342237725000000000) (2694968072402574646959) := rfl
  have hInt2 : 0 < (2694968072402574646959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38082408764 : Int) * 2694968072402574646959 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2105109778084372451324 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((38082408764 : Int)+1) * 2694968072402574646959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 589858294318202195634 rfl
  have hBridge5 : (rdn q11EdgeS001G002082P00AtanRatio) = N3.frac (38082408764) 1099511627776 := root129_rdn_cert (38082408764 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38082408764 : Int) * 274877906944 = (9520602191 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082P00AtanRatio) = q11EdgeS001G002082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082P00AtanUp_exact : rup q11EdgeS001G002082P00AtanRatio = q11EdgeS001G002082P00AtanUp := by
  have hBridge1 : q11EdgeS001G002082P00AtanRatio = N3.frac (93342237725000000000) (2694968072402574646959) := rfl
  have hInt2 : 0 < (2694968072402574646959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38082408765 : Int)-1) * 2694968072402574646959 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2105109778084372451323 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (38082408765 : Int) * 2694968072402574646959 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 589858294318202195635 rfl
  have hBridge5 : (rup q11EdgeS001G002082P00AtanRatio) = N3.frac (38082408765) 1099511627776 := root129_rup_cert (38082408765 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P00AtanUp = N3.frac (38082408765) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38082408765 : Int) * 1099511627776 = (38082408765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082P00AtanRatio) = q11EdgeS001G002082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082P00AtanH0 : Rat := ((8529587259897729671343161576894544192617403540954775456092748044230678305849252996132055445795214965012986037772916773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G002082P00AtanH1 : Rat := ((37617352294663208523498039488533755063702162888980865511996814409005916911305357663178768523707 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G002082P00AtanH2 : Rat := ((298675977990315326473634497632041018770205071491306598798292792897656933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G002082P00AtanH3 : Rat := ((564663253572365764087142491263111920471823698815 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G002082P00AtanH4 : Rat := ((830320724190344091606167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G002082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P00AtanP1 : Rat := ((90641866079274000481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G002082P00AtanP2 : Rat := ((8215947886333042664049842244261588231361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G002082P00AtanP3 : Rat := ((744708848027293941220125375501578864893768024568735853284641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G002082P00AtanP4 : Rat := ((67501799670940391339407136586826399004525494069892063396386475230954576063912321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G002082P00AtanP5 : Rat := ((6118489085883360745356596418709305403869641880015202982912153853399727666792535684810722421695826401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G002082P00AtanP6 : Rat := ((554591268330139183047583524838024096383912314741863996397546684905932478965057683885412218715443463050176692948566498881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G002082P00AtanH6_exact : hsum (-q11EdgeS001G002082P00AtanDown ^ 2) 6 0 = q11EdgeS001G002082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge8 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (-90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082P00AtanH5_exact : hsum (-q11EdgeS001G002082P00AtanDown ^ 2) 5 1 = q11EdgeS001G002082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge8 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (-90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-90641866079274000481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH6)) = q11EdgeS001G002082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P00AtanDown ^ 2) 5 0 q11EdgeS001G002082P00AtanH6 q11EdgeS001G002082P00AtanH5 q11EdgeS001G002082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aee0837fcf053c54 : q11EdgeS001G002082P00AtanH4 = N3.frac (830320724190344091606167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanH4_exact : hsum (-q11EdgeS001G002082P00AtanDown ^ 2) 4 2 = q11EdgeS001G002082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge8 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (-90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P00AtanH4 = N3.frac (830320724190344091606167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aee0837fcf053c54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-90641866079274000481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-90641866079274000481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH5) = N3.frac (-90641866079274000481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-90641866079274000481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830320724190344091606167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH5)) = N3.frac (830320724190344091606167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830320724190344091606167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830320724190344091606167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH5)) = q11EdgeS001G002082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P00AtanDown ^ 2) 4 1 q11EdgeS001G002082P00AtanH5 q11EdgeS001G002082P00AtanH4 q11EdgeS001G002082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_67ef0f2bb9581cc7 : q11EdgeS001G002082P00AtanH3 = N3.frac (564663253572365764087142491263111920471823698815) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanH3_exact : hsum (-q11EdgeS001G002082P00AtanDown ^ 2) 3 3 = q11EdgeS001G002082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge8 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (-90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P00AtanH3 = N3.frac (564663253572365764087142491263111920471823698815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_67ef0f2bb9581cc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P00AtanH4 = N3.frac (830320724190344091606167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aee0837fcf053c54
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-90641866079274000481 : Int) * (830320724190344091606167 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-75261819884906973134107519841164790820566327 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH4) = N3.frac (-75261819884906973134107519841164790820566327) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-75261819884906973134107519841164790820566327 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564663253572365764087142491263111920471823698815 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH4)) = N3.frac (564663253572365764087142491263111920471823698815) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564663253572365764087142491263111920471823698815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564663253572365764087142491263111920471823698815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH4)) = q11EdgeS001G002082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P00AtanDown ^ 2) 3 2 q11EdgeS001G002082P00AtanH4 q11EdgeS001G002082P00AtanH3 q11EdgeS001G002082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f52a825f4e716f8a : q11EdgeS001G002082P00AtanH2 = N3.frac (298675977990315326473634497632041018770205071491306598798292792897656933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanH2_exact : hsum (-q11EdgeS001G002082P00AtanDown ^ 2) 2 4 = q11EdgeS001G002082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge8 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (-90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P00AtanH2 = N3.frac (298675977990315326473634497632041018770205071491306598798292792897656933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f52a825f4e716f8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P00AtanH3 = N3.frac (564663253572365764087142491263111920471823698815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_67ef0f2bb9581cc7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-90641866079274000481 : Int) * (564663253572365764087142491263111920471823698815 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-51182131010193513926673130566529227816717173164653774436807509130015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH3) = N3.frac (-51182131010193513926673130566529227816717173164653774436807509130015) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-51182131010193513926673130566529227816717173164653774436807509130015 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298675977990315326473634497632041018770205071491306598798292792897656933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH3)) = N3.frac (298675977990315326473634497632041018770205071491306598798292792897656933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298675977990315326473634497632041018770205071491306598798292792897656933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298675977990315326473634497632041018770205071491306598798292792897656933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH3)) = q11EdgeS001G002082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P00AtanDown ^ 2) 2 3 q11EdgeS001G002082P00AtanH3 q11EdgeS001G002082P00AtanH2 q11EdgeS001G002082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_281d5d13a2208517 : q11EdgeS001G002082P00AtanH1 = N3.frac (37617352294663208523498039488533755063702162888980865511996814409005916911305357663178768523707) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanH1_exact : hsum (-q11EdgeS001G002082P00AtanDown ^ 2) 1 5 = q11EdgeS001G002082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge8 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (-90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P00AtanH1 = N3.frac (37617352294663208523498039488533755063702162888980865511996814409005916911305357663178768523707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_281d5d13a2208517
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P00AtanH2 = N3.frac (298675977990315326473634497632041018770205071491306598798292792897656933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f52a825f4e716f8a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-90641866079274000481 : Int) * (298675977990315326473634497632041018770205071491306598798292792897656933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-27072547998094350742836833271553352528973025965636399759061095063049508321104667090414984773 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH2) = N3.frac (-27072547998094350742836833271553352528973025965636399759061095063049508321104667090414984773) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-27072547998094350742836833271553352528973025965636399759061095063049508321104667090414984773 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37617352294663208523498039488533755063702162888980865511996814409005916911305357663178768523707 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH2)) = N3.frac (37617352294663208523498039488533755063702162888980865511996814409005916911305357663178768523707) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37617352294663208523498039488533755063702162888980865511996814409005916911305357663178768523707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37617352294663208523498039488533755063702162888980865511996814409005916911305357663178768523707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH2)) = q11EdgeS001G002082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P00AtanDown ^ 2) 1 4 q11EdgeS001G002082P00AtanH2 q11EdgeS001G002082P00AtanH1 q11EdgeS001G002082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d46c1bf42c69db6 : q11EdgeS001G002082P00AtanH0 = N3.frac (8529587259897729671343161576894544192617403540954775456092748044230678305849252996132055445795214965012986037772916773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanH0_exact : hsum (-q11EdgeS001G002082P00AtanDown ^ 2) 0 6 = q11EdgeS001G002082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge8 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (-90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P00AtanH0 = N3.frac (8529587259897729671343161576894544192617403540954775456092748044230678305849252996132055445795214965012986037772916773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6d46c1bf42c69db6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P00AtanH1 = N3.frac (37617352294663208523498039488533755063702162888980865511996814409005916911305357663178768523707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_281d5d13a2208517
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-90641866079274000481 : Int) * (37617352294663208523498039488533755063702162888980865511996814409005916911305357663178768523707 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3409707008949733066018044792807172045177494805397837934804246126285815290611676902346590028299578449199336377903067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH1) = N3.frac (-3409707008949733066018044792807172045177494805397837934804246126285815290611676902346590028299578449199336377903067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3409707008949733066018044792807172045177494805397837934804246126285815290611676902346590028299578449199336377903067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529587259897729671343161576894544192617403540954775456092748044230678305849252996132055445795214965012986037772916773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH1)) = N3.frac (8529587259897729671343161576894544192617403540954775456092748044230678305849252996132055445795214965012986037772916773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529587259897729671343161576894544192617403540954775456092748044230678305849252996132055445795214965012986037772916773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529587259897729671343161576894544192617403540954775456092748044230678305849252996132055445795214965012986037772916773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P00AtanDown ^ 2)) * q11EdgeS001G002082P00AtanH1)) = q11EdgeS001G002082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P00AtanDown ^ 2) 0 5 q11EdgeS001G002082P00AtanH1 q11EdgeS001G002082P00AtanH0 q11EdgeS001G002082P00AtanH1_exact hBridge33
theorem q11EdgeS001G002082P00AtanP0_exact : (q11EdgeS001G002082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G002082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f7b6981ea44749f8 : q11EdgeS001G002082P00AtanP1 = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanP1_exact : (q11EdgeS001G002082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G002082P00AtanP1 = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f7b6981ea44749f8
  have hBridge2 : q11EdgeS001G002082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge10 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (90641866079274000481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P00AtanP0 * (q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90641866079274000481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (90641866079274000481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P00AtanP0 * (q11EdgeS001G002082P00AtanDown ^ 2)) = q11EdgeS001G002082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00AtanDown ^ 2) 0 q11EdgeS001G002082P00AtanP0 q11EdgeS001G002082P00AtanP1 q11EdgeS001G002082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1b2d68e930775874 : q11EdgeS001G002082P00AtanP2 = N3.frac (8215947886333042664049842244261588231361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanP2_exact : (q11EdgeS001G002082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G002082P00AtanP2 = N3.frac (8215947886333042664049842244261588231361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1b2d68e930775874
  have hBridge2 : q11EdgeS001G002082P00AtanP1 = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f7b6981ea44749f8
  have hBridge3 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge10 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90641866079274000481 : Int) * (90641866079274000481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (8215947886333042664049842244261588231361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P00AtanP1 * (q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (8215947886333042664049842244261588231361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8215947886333042664049842244261588231361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (8215947886333042664049842244261588231361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P00AtanP1 * (q11EdgeS001G002082P00AtanDown ^ 2)) = q11EdgeS001G002082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00AtanDown ^ 2) 1 q11EdgeS001G002082P00AtanP1 q11EdgeS001G002082P00AtanP2 q11EdgeS001G002082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fcbcb0ba879b8d4b : q11EdgeS001G002082P00AtanP3 = N3.frac (744708848027293941220125375501578864893768024568735853284641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanP3_exact : (q11EdgeS001G002082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G002082P00AtanP3 = N3.frac (744708848027293941220125375501578864893768024568735853284641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fcbcb0ba879b8d4b
  have hBridge2 : q11EdgeS001G002082P00AtanP2 = N3.frac (8215947886333042664049842244261588231361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1b2d68e930775874
  have hBridge3 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge10 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8215947886333042664049842244261588231361 : Int) * (90641866079274000481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (744708848027293941220125375501578864893768024568735853284641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P00AtanP2 * (q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (744708848027293941220125375501578864893768024568735853284641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (744708848027293941220125375501578864893768024568735853284641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (744708848027293941220125375501578864893768024568735853284641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P00AtanP2 * (q11EdgeS001G002082P00AtanDown ^ 2)) = q11EdgeS001G002082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00AtanDown ^ 2) 2 q11EdgeS001G002082P00AtanP2 q11EdgeS001G002082P00AtanP3 q11EdgeS001G002082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2fd2742a4073d481 : q11EdgeS001G002082P00AtanP4 = N3.frac (67501799670940391339407136586826399004525494069892063396386475230954576063912321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanP4_exact : (q11EdgeS001G002082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G002082P00AtanP4 = N3.frac (67501799670940391339407136586826399004525494069892063396386475230954576063912321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2fd2742a4073d481
  have hBridge2 : q11EdgeS001G002082P00AtanP3 = N3.frac (744708848027293941220125375501578864893768024568735853284641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fcbcb0ba879b8d4b
  have hBridge3 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge10 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (744708848027293941220125375501578864893768024568735853284641 : Int) * (90641866079274000481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (67501799670940391339407136586826399004525494069892063396386475230954576063912321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P00AtanP3 * (q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (67501799670940391339407136586826399004525494069892063396386475230954576063912321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67501799670940391339407136586826399004525494069892063396386475230954576063912321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (67501799670940391339407136586826399004525494069892063396386475230954576063912321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P00AtanP3 * (q11EdgeS001G002082P00AtanDown ^ 2)) = q11EdgeS001G002082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00AtanDown ^ 2) 3 q11EdgeS001G002082P00AtanP3 q11EdgeS001G002082P00AtanP4 q11EdgeS001G002082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4f8bd5b0b9e2cc71 : q11EdgeS001G002082P00AtanP5 = N3.frac (6118489085883360745356596418709305403869641880015202982912153853399727666792535684810722421695826401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanP5_exact : (q11EdgeS001G002082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G002082P00AtanP5 = N3.frac (6118489085883360745356596418709305403869641880015202982912153853399727666792535684810722421695826401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4f8bd5b0b9e2cc71
  have hBridge2 : q11EdgeS001G002082P00AtanP4 = N3.frac (67501799670940391339407136586826399004525494069892063396386475230954576063912321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2fd2742a4073d481
  have hBridge3 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge10 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67501799670940391339407136586826399004525494069892063396386475230954576063912321 : Int) * (90641866079274000481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6118489085883360745356596418709305403869641880015202982912153853399727666792535684810722421695826401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P00AtanP4 * (q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (6118489085883360745356596418709305403869641880015202982912153853399727666792535684810722421695826401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6118489085883360745356596418709305403869641880015202982912153853399727666792535684810722421695826401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6118489085883360745356596418709305403869641880015202982912153853399727666792535684810722421695826401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P00AtanP4 * (q11EdgeS001G002082P00AtanDown ^ 2)) = q11EdgeS001G002082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00AtanDown ^ 2) 4 q11EdgeS001G002082P00AtanP4 q11EdgeS001G002082P00AtanP5 q11EdgeS001G002082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8fabe21c00a9a812 : q11EdgeS001G002082P00AtanP6 = N3.frac (554591268330139183047583524838024096383912314741863996397546684905932478965057683885412218715443463050176692948566498881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanP6_exact : (q11EdgeS001G002082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G002082P00AtanP6 = N3.frac (554591268330139183047583524838024096383912314741863996397546684905932478965057683885412218715443463050176692948566498881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8fabe21c00a9a812
  have hBridge2 : q11EdgeS001G002082P00AtanP5 = N3.frac (6118489085883360745356596418709305403869641880015202982912153853399727666792535684810722421695826401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4f8bd5b0b9e2cc71
  have hBridge3 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9520602191 : Int) * (9520602191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (90641866079274000481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P00AtanDown ^ 2) = (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanDown) := pow_two q11EdgeS001G002082P00AtanDown
  have hBridge10 : (q11EdgeS001G002082P00AtanDown ^ 2) = N3.frac (90641866079274000481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6118489085883360745356596418709305403869641880015202982912153853399727666792535684810722421695826401 : Int) * (90641866079274000481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (554591268330139183047583524838024096383912314741863996397546684905932478965057683885412218715443463050176692948566498881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P00AtanP5 * (q11EdgeS001G002082P00AtanDown ^ 2)) = N3.frac (554591268330139183047583524838024096383912314741863996397546684905932478965057683885412218715443463050176692948566498881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (554591268330139183047583524838024096383912314741863996397546684905932478965057683885412218715443463050176692948566498881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (554591268330139183047583524838024096383912314741863996397546684905932478965057683885412218715443463050176692948566498881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P00AtanP5 * (q11EdgeS001G002082P00AtanDown ^ 2)) = q11EdgeS001G002082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P00AtanDown ^ 2) 5 q11EdgeS001G002082P00AtanP5 q11EdgeS001G002082P00AtanP6 q11EdgeS001G002082P00AtanP5_exact hBridge19
def q11EdgeS001G002082P00AtanSeries : QI := ⟨((79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809 : Rat) / (45045 * 2 ^ 494)), ((79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G002082P00AtanShifted : QI := ⟨((79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809 : Rat) / (45045 * 2 ^ 494)), ((79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G002082P00AtanPositive : QI := ⟨((67504862987331474060824012287039642564802707494131869782213441344840127181386961676069153586080460242643208456700923072570408078102252785944796790724191017578497289813 : Rat) / (859165191650390625 * 2 ^ 494)), ((67504862987371440431780576960918792954203064317924625703947939401020292414480800241804072622055382627552384911099031120813924443174141420151190223703183145250465010091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G002082P00AtanValue : QI := ⟨((1689041634793 : Rat) / 1099511627776), ((1689041634795 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_48bb229f23ad1142 : q11EdgeS001G002082P00AtanSeries.lo = N3.frac (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b478dd0b9a1c032 : q11EdgeS001G002082P00AtanSeries.hi = N3.frac (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanSeries_exact : atser q11EdgeS001G002082P00AtanRatio = q11EdgeS001G002082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082P00AtanRatio q11EdgeS001G002082P00AtanDown q11EdgeS001G002082P00AtanUp q11EdgeS001G002082P00AtanH0 q11EdgeS001G002082P00AtanP6 q11EdgeS001G002082P00AtanSeries
    q11EdgeS001G002082P00AtanDown_exact q11EdgeS001G002082P00AtanUp_exact q11EdgeS001G002082P00AtanH0_exact q11EdgeS001G002082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P00AtanDown = N3.frac (9520602191) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G002082P00AtanUp = N3.frac (38082408765) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082P00AtanH0 = N3.frac (8529587259897729671343161576894544192617403540954775456092748044230678305849252996132055445795214965012986037772916773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6d46c1bf42c69db6
  have hBridge7 : q11EdgeS001G002082P00AtanP6 = N3.frac (554591268330139183047583524838024096383912314741863996397546684905932478965057683885412218715443463050176692948566498881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8fabe21c00a9a812
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9520602191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9520602191 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9520602191 : Int) * (8529587259897729671343161576894544192617403540954775456092748044230678305849252996132055445795214965012986037772916773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (81206807154908011544915414021849212416179578176745193439189641329113560788084566190688161602571405333218623214673240189484449643 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanH0) = N3.frac (81206807154908011544915414021849212416179578176745193439189641329113560788084566190688161602571405333218623214673240189484449643) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9520602191 : Int) * (554591268330139183047583524838024096383912314741863996397546684905932478965057683885412218715443463050176692948566498881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5280042844373392017457773763828395132143470760883271963526499075340207388132789597640840962440422239852139765823256459555647648271 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanP6) = N3.frac (5280042844373392017457773763828395132143470760883271963526499075340207388132789597640840962440422239852139765823256459555647648271) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5280042844373392017457773763828395132143470760883271963526499075340207388132789597640840962440422239852139765823256459555647648271 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5280042844373392017457773763828395132143470760883271963526499075340207388132789597640840962440422239852139765823256459555647648271 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanP6) / (13 : Rat)) = N3.frac (5280042844373392017457773763828395132143470760883271963526499075340207388132789597640840962440422239852139765823256459555647648271) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((81206807154908011544915414021849212416179578176745193439189641329113560788084566190688161602571405333218623214673240189484449643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5280042844373392017457773763828395132143470760883271963526499075340207388132789597640840962440422239852139765823256459555647648271 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanH0) - ((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanP6) / (13 : Rat))) = N3.frac (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((81206807154908011544915414021849212416179578176745193439189641329113560788084566190688161602571405333218623214673240189484449643 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5280042844373392017457773763828395132143470760883271963526499075340207388132789597640840962440422239852139765823256459555647648271 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (79765567292152869246649053516597662174411515996525124626355659472618067908445015506883887189013555044019311819599379356130631231334720811274301770648839 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanH0) + ((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanP6) / (13 : Rat))) = N3.frac (79765567292152869246649053516597662174411515996525124626355659472618067908445015506883887189013555044019311819599379356130631231334720811274301770648839) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38082408765 : Int) * 274877906944 - (9520602191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G002082P00AtanUp - q11EdgeS001G002082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((79765567292152869246649053516597662174411515996525124626355659472618067908445015506883887189013555044019311819599379356130631231334720811274301770648839 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanH0) + ((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P00AtanUp - q11EdgeS001G002082P00AtanDown)) = N3.frac (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082P00AtanSeries.lo = N3.frac (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48bb229f23ad1142
  have hBridge52 : q11EdgeS001G002082P00AtanSeries.hi = N3.frac (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7b478dd0b9a1c032
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanH0) - ((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanP6) / (13 : Rat))) = q11EdgeS001G002082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanH0) + ((q11EdgeS001G002082P00AtanDown * q11EdgeS001G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P00AtanUp - q11EdgeS001G002082P00AtanDown)) = q11EdgeS001G002082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6226922044ccd9e6 : q11EdgeS001G002082P00AtanShifted.lo = N3.frac (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0eb6666f832993a6 : q11EdgeS001G002082P00AtanShifted.hi = N3.frac (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanShifted_exact : atanS q11EdgeS001G002082P00AtanReduced = q11EdgeS001G002082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082P00AtanReduced q11EdgeS001G002082P00AtanRatio q11EdgeS001G002082P00AtanIndex q11EdgeS001G002082P00AtanSeries q11EdgeS001G002082P00AtanShifted
    q11EdgeS001G002082P00AtanIndex_exact q11EdgeS001G002082P00AtanRatio_exact q11EdgeS001G002082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P00AtanSeries.lo = N3.frac (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48bb229f23ad1142
  have hBridge5 : q11EdgeS001G002082P00AtanSeries.hi = N3.frac (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7b478dd0b9a1c032
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082P00AtanSeries.lo) = N3.frac (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082P00AtanSeries.hi) = N3.frac (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082P00AtanShifted.lo = N3.frac (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6226922044ccd9e6
  have hBridge17 : q11EdgeS001G002082P00AtanShifted.hi = N3.frac (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0eb6666f832993a6
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082P00AtanSeries.lo) = q11EdgeS001G002082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082P00AtanSeries.hi) = q11EdgeS001G002082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_497ae6a0fd79b03f : q11EdgeS001G002082P00AtanPositive.lo = N3.frac (67504862987331474060824012287039642564802707494131869782213441344840127181386961676069153586080460242643208456700923072570408078102252785944796790724191017578497289813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14f77ffbc2273663 : q11EdgeS001G002082P00AtanPositive.hi = N3.frac (67504862987371440431780576960918792954203064317924625703947939401020292414480800241804072622055382627552384911099031120813924443174141420151190223703183145250465010091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P00AtanPositive_exact : atanP q11EdgeS001G002082P00AtanMagnitude = q11EdgeS001G002082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082P00AtanMagnitude q11EdgeS001G002082P00AtanReduced q11EdgeS001G002082P00AtanShifted q11EdgeS001G002082P00AtanPositive
    q11EdgeS001G002082P00AtanReduced_exact q11EdgeS001G002082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P00AtanMagnitude = N3.frac (2694968072402574646959) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (2694968072402574646959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2601625834677574646958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082P00AtanShifted.lo = N3.frac (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6226922044ccd9e6
  have hBridge24 : q11EdgeS001G002082P00AtanShifted.hi = N3.frac (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0eb6666f832993a6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (79765567294248258068146372709224496793695686508522550232253914962242370373858896897800239794212164700301006527483190414418903870375749043617402390138119 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67504862987331474060824012287039642564802707494131869782213441344840127181386961676069153586080460242643208456700923072570408078102252785944796790724191017578497289813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P00AtanShifted.hi) = N3.frac (67504862987331474060824012287039642564802707494131869782213441344840127181386961676069153586080460242643208456700923072570408078102252785944796790724191017578497289813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (79765567292152869210058356605090055493429143813194346360601407099696993201206376914776249989253323132368283949887253233955302654179553546553663568130809 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67504862987371440431780576960918792954203064317924625703947939401020292414480800241804072622055382627552384911099031120813924443174141420151190223703183145250465010091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P00AtanShifted.lo) = N3.frac (67504862987371440431780576960918792954203064317924625703947939401020292414480800241804072622055382627552384911099031120813924443174141420151190223703183145250465010091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082P00AtanPositive.lo = N3.frac (67504862987331474060824012287039642564802707494131869782213441344840127181386961676069153586080460242643208456700923072570408078102252785944796790724191017578497289813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_497ae6a0fd79b03f
  have hBridge46 : q11EdgeS001G002082P00AtanPositive.hi = N3.frac (67504862987371440431780576960918792954203064317924625703947939401020292414480800241804072622055382627552384911099031120813924443174141420151190223703183145250465010091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14f77ffbc2273663
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67504862987331474060824012287039642564802707494131869782213441344840127181386961676069153586080460242643208456700923072570408078102252785944796790724191017578497289813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67504862987331474060824012287039642564802707494131869782213441344840127181386961676069153586080460242643208456700923072570408078102252785944796790724191017578497289813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P00AtanShifted.hi) = q11EdgeS001G002082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67504862987371440431780576960918792954203064317924625703947939401020292414480800241804072622055382627552384911099031120813924443174141420151190223703183145250465010091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67504862987371440431780576960918792954203064317924625703947939401020292414480800241804072622055382627552384911099031120813924443174141420151190223703183145250465010091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P00AtanShifted.lo) = q11EdgeS001G002082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082P00AtanValue_exact : atanI q11EdgeS001G002082P00AtanArgument = q11EdgeS001G002082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082P00AtanArgument q11EdgeS001G002082P00AtanMagnitude q11EdgeS001G002082P00AtanPositive q11EdgeS001G002082P00AtanValue
    q11EdgeS001G002082P00AtanMagnitude_exact q11EdgeS001G002082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P00AtanArgument = N3.frac (2694968072402574646959) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (2694968072402574646959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694968072402574646959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P00AtanPositive.lo = N3.frac (67504862987331474060824012287039642564802707494131869782213441344840127181386961676069153586080460242643208456700923072570408078102252785944796790724191017578497289813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_497ae6a0fd79b03f
  have hBridge10 : q11EdgeS001G002082P00AtanPositive.hi = N3.frac (67504862987371440431780576960918792954203064317924625703947939401020292414480800241804072622055382627552384911099031120813924443174141420151190223703183145250465010091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14f77ffbc2273663
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1689041634793 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67504862987331474060824012287039642564802707494131869782213441344840127181386961676069153586080460242643208456700923072570408078102252785944796790724191017578497289813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29249315720739852924451806834749613792097290491392698936543026321688241809607103342146388647129794883374024359489090381407765598369932493485265857691384978296052645888 rfl
  have hInt13 : (67504862987331474060824012287039642564802707494131869782213441344840127181386961676069153586080460242643208456700923072570408078102252785944796790724191017578497289813 : Int) * 1099511627776 < ((1689041634793 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14694172857067606470105707920260753783666960551214684029222825317788280057623003644828357731774891316905476925624585033693938796778049010146559447908615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G002082P00AtanPositive.lo) = N3.frac (1689041634793) 1099511627776 := root129_rdn_cert (1689041634793 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1689041634795 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67504862987371440431780576960918792954203064317924625703947939401020292414480800241804072622055382627552384911099031120813924443174141420151190223703183145250465010091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29249316729684268299777525037229834099935309032146531015738546845860625909743003323527256814973729977970537533330431164593004658087028430861835660586226466087675887615 rfl
  have hInt17 : (67504862987371440431780576960918792954203064317924625703947939401020292414480800241804072622055382627552384911099031120813924443174141420151190223703183145250465010091 : Int) * 1099511627776 ≤ (1689041634795 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14694171848123191094779989717780533475828942010460851950027304793615895957487103663447489563930956222308963751783244250508699737060953072769989645013773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G002082P00AtanPositive.hi) = N3.frac (1689041634795) 1099511627776 := root129_rup_cert (1689041634795 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082P00AtanValue.lo = N3.frac (1689041634793) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G002082P00AtanValue.hi = N3.frac (1689041634795) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689041634793 : Int) * 1099511627776 = (1689041634793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082P00AtanPositive.lo) = q11EdgeS001G002082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689041634795 : Int) * 1099511627776 = (1689041634795 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082P00AtanPositive.hi) = q11EdgeS001G002082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082P00 : EV := ⟨⟨((-211952601079 : Rat) / 549755813888), ((-423905202155 : Rat) / 1099511627776)⟩, ⟨((422091246909 : Rat) / 549755813888), ((844182493819 : Rat) / 1099511627776)⟩, ⟨((1689041634793 : Rat) / 1099511627776), ((1689041634795 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G002082P00AtU_exact : edge q11EdgeS001G002082P00U q11EdgeS001G002082Y = q11EdgeS001G002082P00 := by
  refine q11Edge082_exact q11EdgeS001G002082P00U q11EdgeS001G002082Y q11EdgeS001G002082P00LogArgument q11EdgeS001G002082P00AtanArgument q11EdgeS001G002082P00LogValue q11EdgeS001G002082P00AtanValue q11EdgeS001G002082P00
    q11EdgeS001G002082P00LogArgument_exact q11EdgeS001G002082P00AtanArgument_exact q11EdgeS001G002082P00LogValue_exact q11EdgeS001G002082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P00U = N3.frac (2694968072402574646959) (1251329154416355205000) := rfl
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
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (2694968072402574646959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694968072402574646959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082P00LogValue.lo = N3.frac (422091246909) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G002082P00LogValue.hi = N3.frac (844182493819) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (422091246909 : Int) * (549755813888 : Int) = (422091246909 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.lo) = N3.frac (422091246909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844182493819 : Int) * (1099511627776 : Int) = (844182493819 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.hi) = N3.frac (844182493819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082P00AtanValue.lo = N3.frac (1689041634793) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G002082P00AtanValue.hi = N3.frac (1689041634795) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((422091246909 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127664566979 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.lo) - (1 : Rat)) = N3.frac (-127664566979) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2694968072402574646959 : Int) * (-127664566979 : Int) * (687925477727946185343280087040000 : Int) = (-344051931985505012468744534166861 : Int) * 1251329154416355205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.lo) - (1 : Rat))) = N3.frac (-344051931985505012468744534166861) (687925477727946185343280087040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (1689041634793 : Int) * (4299534235799663658395500544 : Int) = (492684143132096366143515625 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082P00AtanValue.lo) = N3.frac (492684143132096366143515625) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-344051931985505012468744534166861 : Int) * 4299534235799663658395500544 + (492684143132096366143515625 : Int) * 687925477727946185343280087040000) * (687925477727946185343280087040000 : Int) = (-265222469084369593885782034166861 : Int) * 687925477727946185343280087040000 * 4299534235799663658395500544 := rfl
  have hBridge57 : ((q11EdgeS001G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P00AtanValue.lo)) = N3.frac (-265222469084369593885782034166861) (687925477727946185343280087040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844182493819 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255329133957 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.hi) - (1 : Rat)) = N3.frac (-255329133957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2694968072402574646959 : Int) * (-255329133957 : Int) * (1375850955455892370686560174080000 : Int) = (-688103863968315056865086493686763 : Int) * 1251329154416355205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.hi) - (1 : Rat))) = N3.frac (-688103863968315056865086493686763) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (1689041634795 : Int) * (4299534235799663658395500544 : Int) = (492684143132679755129296875 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082P00AtanValue.hi) = N3.frac (492684143132679755129296875) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375850955455892370686560174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-688103863968315056865086493686763 : Int) * 4299534235799663658395500544 + (492684143132679755129296875 : Int) * 1375850955455892370686560174080000) * (1375850955455892370686560174080000 : Int) = (-530444938165857535223711493686763 : Int) * 1375850955455892370686560174080000 * 4299534235799663658395500544 := rfl
  have hBridge77 : ((q11EdgeS001G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P00AtanValue.hi)) = N3.frac (-530444938165857535223711493686763) (1375850955455892370686560174080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687925477727946185343280087040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-423905202158 : Int) * 687925477727946185343280087040000 ≤ (-265222469084369593885782034166861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178705771931820513965249725988864 rfl
  have hInt80 : (-265222469084369593885782034166861 : Int) * 1099511627776 < ((-423905202158 : Int)+1) * 687925477727946185343280087040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509219705796125671378030361051135 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P00AtanValue.lo))) = N3.frac (-423905202158) 1099511627776 := root129_rdn_cert (-423905202158 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375850955455892370686560174080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-423905202155 : Int)-1) * 1375850955455892370686560174080000 < (-530444938165857535223711493686763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774120116526098369907817722150911 rfl
  have hInt84 : (-530444938165857535223711493686763 : Int) * 1099511627776 ≤ (-423905202155 : Int) * 1375850955455892370686560174080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 601730838929794000778742451929088 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P00AtanValue.hi))) = N3.frac (-423905202155) 1099511627776 := root129_rup_cert (-423905202155 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082P00.g.lo = N3.frac (-211952601079) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-423905202158 : Int) * 549755813888 = (-211952601079 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P00AtanValue.lo))) = q11EdgeS001G002082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082P00.g.hi = N3.frac (-423905202155) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-423905202155 : Int) * 1099511627776 = (-423905202155 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P00AtanValue.hi))) = q11EdgeS001G002082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082P00.l.lo = N3.frac (422091246909) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (422091246909 : Int) * 549755813888 = (422091246909 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.lo) = q11EdgeS001G002082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082P00.l.hi = N3.frac (844182493819) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844182493819 : Int) * 1099511627776 = (844182493819 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P00LogValue.hi) = q11EdgeS001G002082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082P00.a.lo = N3.frac (1689041634793) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1689041634793 : Int) * 1099511627776 = (1689041634793 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G002082P00AtanValue.lo = q11EdgeS001G002082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082P00.a.hi = N3.frac (1689041634795) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1689041634795 : Int) * 1099511627776 = (1689041634795 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G002082P00AtanValue.hi = q11EdgeS001G002082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082P00_exact : edge (q11EdgeS001G002082X - pinnedEdge 0) q11EdgeS001G002082Y = q11EdgeS001G002082P00 := by
  rw [q11EdgeS001G002082P00U_exact]
  exact q11EdgeS001G002082P00AtU_exact

end Li2Lean.P0.Q11Data
end
