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
def q11EdgeS001G002082P08U : Rat := ((1443638917986219441959 : Rat) / 1251329154416355205000)
def q11EdgeS001G002082P08LogArgument : Rat := ((2092806098867932837376324024503921369757681 : Rat) / 1565824652692350529045644796730592025000000)
def q11EdgeS001G002082P08AtanArgument : Rat := ((1443638917986219441959 : Rat) / 93342237725000000000)
theorem q11EdgeS001G002082P08U_exact : q11EdgeS001G002082X - pinnedEdge 8 = q11EdgeS001G002082P08U := by
  have hBridge1 : q11EdgeS001G002082X = N3.frac (3007800361006663448209) (1251329154416355205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007800361006663448209 : Int) * 32 - (40 : Int) * 1251329154416355205000) * (1251329154416355205000 : Int) = (1443638917986219441959 : Int) * 1251329154416355205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G002082X - pinnedEdge 8) = N3.frac (1443638917986219441959) (1251329154416355205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G002082P08U = N3.frac (1443638917986219441959) (1251329154416355205000) := rfl
  have hInt9 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1443638917986219441959 : Int) * 1251329154416355205000 = (1443638917986219441959 : Int) * 1251329154416355205000 := rfl
  have hBridge12 : (q11EdgeS001G002082X - pinnedEdge 8) = q11EdgeS001G002082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G002082P08LogArgument_exact : q11EdgeS001G002082P08U ^ 2 + q11EdgeS001G002082Y ^ 2 = q11EdgeS001G002082P08LogArgument := by
  have hBridge1 : q11EdgeS001G002082P08U = N3.frac (1443638917986219441959) (1251329154416355205000) := rfl
  have hInt2 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1443638917986219441959 : Int) * (1443638917986219441959 : Int) * (1565824652692350529045644796730592025000000 : Int) = (2084093325524422424200699024503921369757681 : Int) * 1251329154416355205000 * 1251329154416355205000 := rfl
  have hBridge6 : (q11EdgeS001G002082P08U * q11EdgeS001G002082P08U) = N3.frac (2084093325524422424200699024503921369757681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08U ^ 2) = (q11EdgeS001G002082P08U * q11EdgeS001G002082P08U) := pow_two q11EdgeS001G002082P08U
  have hBridge8 : (q11EdgeS001G002082P08U ^ 2) = N3.frac (2084093325524422424200699024503921369757681) (1565824652692350529045644796730592025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2084093325524422424200699024503921369757681 : Int) * 62632986107694021161825791869223681 + (348510933740416527025000000000000 : Int) * 1565824652692350529045644796730592025000000) * (1565824652692350529045644796730592025000000 : Int) = (2092806098867932837376324024503921369757681 : Int) * 1565824652692350529045644796730592025000000 * 62632986107694021161825791869223681 := rfl
  have hBridge21 : ((q11EdgeS001G002082P08U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = N3.frac (2092806098867932837376324024503921369757681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G002082P08LogArgument = N3.frac (2092806098867932837376324024503921369757681) (1565824652692350529045644796730592025000000) := rfl
  have hInt23 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2092806098867932837376324024503921369757681 : Int) * 1565824652692350529045644796730592025000000 = (2092806098867932837376324024503921369757681 : Int) * 1565824652692350529045644796730592025000000 := rfl
  have hBridge26 : ((q11EdgeS001G002082P08U ^ 2) + (q11EdgeS001G002082Y ^ 2)) = q11EdgeS001G002082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G002082P08AtanArgument_exact : q11EdgeS001G002082P08U / q11EdgeS001G002082Y = q11EdgeS001G002082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G002082P08U = N3.frac (1443638917986219441959) (1251329154416355205000) := rfl
  have hBridge2 : q11EdgeS001G002082Y = N3.frac (18668447545000000) (250265830883271041) := rfl
  have hInt3 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18668447545000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1443638917986219441959 : Int) * 250265830883271041 * (93342237725000000000 : Int) = (1443638917986219441959 : Int) * 1251329154416355205000 * (18668447545000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G002082P08U / q11EdgeS001G002082Y) = N3.frac (1443638917986219441959) (93342237725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G002082P08AtanArgument = N3.frac (1443638917986219441959) (93342237725000000000) := rfl
  have hInt10 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1443638917986219441959 : Int) * 93342237725000000000 = (1443638917986219441959 : Int) * 93342237725000000000 := rfl
  have hBridge13 : (q11EdgeS001G002082P08U / q11EdgeS001G002082Y) = q11EdgeS001G002082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G002082P08LogK : Int := 1
def q11EdgeS001G002082P08LogDown : Rat := ((734777242275 : Rat) / 1099511627776)
def q11EdgeS001G002082P08LogUp : Rat := ((183694310569 : Rat) / 274877906944)
def q11EdgeS001G002082P08LogY : Rat := ((-364734385501 : Rat) / 1834288870051)
theorem q11EdgeS001G002082P08LogK_exact : logRed q11EdgeS001G002082P08LogArgument = q11EdgeS001G002082P08LogK := by
  have hBridge1 : q11EdgeS001G002082P08LogArgument = N3.frac (2092806098867932837376324024503921369757681) (1565824652692350529045644796730592025000000) := rfl
  have hInt2 : (1565824652692350529045644796730592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-472831512405679553299931775253991928647279 : Int) * 2092806098867932837376324024503921369757681 + (631963911922121319613875438440346980093054 : Int) * 1565824652692350529045644796730592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G002082P08LogArgument.num = (2092806098867932837376324024503921369757681 : Int) ∧ q11EdgeS001G002082P08LogArgument.den = (1565824652692350529045644796730592025000000 : Nat) := N3.canonical hInt2 (-472831512405679553299931775253991928647279) (631963911922121319613875438440346980093054) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2092806098867932837376324024503921369757681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2092806098867932837376324024503921369757681 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2092806098867932837376324024503921369757681 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565824652692350529045644796730592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565824652692350529045644796730592025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565824652692350529045644796730592025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2092806098867932837376324024503921369757681 : Int) * 1 * (1565824652692350529045644796730592025000000 : Int) = (2092806098867932837376324024503921369757681 : Int) * 1565824652692350529045644796730592025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G002082P08LogArgument / pow2z (0 : Int)) = N3.frac (2092806098867932837376324024503921369757681) (1565824652692350529045644796730592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt41 : (4 : Int) * 1565824652692350529045644796730592025000000 < (2092806098867932837376324024503921369757681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15119685834396395946392886589396009273042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G002082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G002082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G002082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2092806098867932837376324024503921369757681 : Int) - (Nat.log2 1565824652692350529045644796730592025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G002082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G002082P08LogDown_exact : rdn (q11EdgeS001G002082P08LogArgument / pow2z q11EdgeS001G002082P08LogK) = q11EdgeS001G002082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P08LogArgument = N3.frac (2092806098867932837376324024503921369757681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3131649305384701058091289593461184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2092806098867932837376324024503921369757681 : Int) * 1 * (3131649305384701058091289593461184050000000 : Int) = (2092806098867932837376324024503921369757681 : Int) * 1565824652692350529045644796730592025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P08LogArgument / pow2z q11EdgeS001G002082P08LogK) = N3.frac (2092806098867932837376324024503921369757681) (3131649305384701058091289593461184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3131649305384701058091289593461184050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734777242275 : Int) * 3131649305384701058091289593461184050000000 ≤ (2092806098867932837376324024503921369757681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2831273432291978583707207642163701238947456 rfl
  have hInt18 : (2092806098867932837376324024503921369757681 : Int) * 1099511627776 < ((734777242275 : Int)+1) * 3131649305384701058091289593461184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300375873092722474384081951297482811052543 rfl
  have hBridge19 : (rdn (q11EdgeS001G002082P08LogArgument / pow2z q11EdgeS001G002082P08LogK)) = N3.frac (734777242275) 1099511627776 := root129_rdn_cert (734777242275 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P08LogDown = N3.frac (734777242275) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734777242275 : Int) * 1099511627776 = (734777242275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G002082P08LogArgument / pow2z q11EdgeS001G002082P08LogK)) = q11EdgeS001G002082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P08LogUp_exact : rup (q11EdgeS001G002082P08LogArgument / pow2z q11EdgeS001G002082P08LogK) = q11EdgeS001G002082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G002082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G002082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P08LogArgument = N3.frac (2092806098867932837376324024503921369757681) (1565824652692350529045644796730592025000000) := rfl
  have hInt10 : (1565824652692350529045644796730592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3131649305384701058091289593461184050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2092806098867932837376324024503921369757681 : Int) * 1 * (3131649305384701058091289593461184050000000 : Int) = (2092806098867932837376324024503921369757681 : Int) * 1565824652692350529045644796730592025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P08LogArgument / pow2z q11EdgeS001G002082P08LogK) = N3.frac (2092806098867932837376324024503921369757681) (3131649305384701058091289593461184050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3131649305384701058091289593461184050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734777242276 : Int)-1) * 3131649305384701058091289593461184050000000 < (2092806098867932837376324024503921369757681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2831273432291978583707207642163701238947455 rfl
  have hInt18 : (2092806098867932837376324024503921369757681 : Int) * 1099511627776 ≤ (734777242276 : Int) * 3131649305384701058091289593461184050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300375873092722474384081951297482811052544 rfl
  have hBridge19 : (rup (q11EdgeS001G002082P08LogArgument / pow2z q11EdgeS001G002082P08LogK)) = N3.frac (734777242276) 1099511627776 := root129_rup_cert (734777242276 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G002082P08LogUp = N3.frac (183694310569) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734777242276 : Int) * 274877906944 = (183694310569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G002082P08LogArgument / pow2z q11EdgeS001G002082P08LogK)) = q11EdgeS001G002082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G002082P08LogY_exact : logCoordinate q11EdgeS001G002082P08LogDown = q11EdgeS001G002082P08LogY := by
  have hBridge1 : q11EdgeS001G002082P08LogDown = N3.frac (734777242275) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734777242275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364734385501 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G002082P08LogDown - (1 : Rat)) = N3.frac (-364734385501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734777242275 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834288870051 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G002082P08LogDown + (1 : Rat)) = N3.frac (1834288870051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364734385501 : Int) * 1099511627776 * (1834288870051 : Int) = (-364734385501 : Int) * 1099511627776 * (1834288870051 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G002082P08LogDown - (1 : Rat)) / (q11EdgeS001G002082P08LogDown + (1 : Rat))) = N3.frac (-364734385501) (1834288870051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G002082P08LogDown = ((q11EdgeS001G002082P08LogDown - (1 : Rat)) / (q11EdgeS001G002082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G002082P08LogDown = N3.frac (-364734385501) (1834288870051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt23 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364734385501 : Int) * 1834288870051 = (-364734385501 : Int) * 1834288870051 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G002082P08LogDown = q11EdgeS001G002082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G002082P08LogH0 : Rat := ((1514275215388293330867590347052853348637813593177492093390425313942984946214156969471282034427059702362573455370832140430104908 : Rat) / 1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465)
def q11EdgeS001G002082P08LogH1 : Rat := ((151634991456862939865038022634689299188992733170345372299547241810823227600006033846699782821111253443 : Rat) / 444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465)
def q11EdgeS001G002082P08LogH2 : Rat := ((27165226370363149328939394783021774012069163428365088409081342157815203592288 : Rat) / 131980455927472788336860001361243787284838261086677612933209983085798569530465)
def q11EdgeS001G002082P08LogH3 : Rat := ((1156323248900772094146138426457279678720689933918239 : Rat) / 7845202502256652458599468213240870392283698081924293)
def q11EdgeS001G002082P08LogH4 : Rat := ((38208052794423846723357620 : Rat) / 333096950220504462109517499)
def q11EdgeS001G002082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P08LogP1 : Rat := ((133031171966792079021001 : Rat) / 3364615658792974364742601)
def q11EdgeS001G002082P08LogP2 : Rat := ((17697292714858206706063517302091441902599042001 : Rat) / 11320638531394880892639925271631847607912984245201)
def q11EdgeS001G002082P08LogP3 : Rat := ((2354291590496958753908663202947612262956714592853878861951592560063001 : Rat) / 38089597670266316980334776727631684642088964238579397671922073040634507801)
def q11EdgeS001G002082P08LogP4 : Rat := ((313194169435373356369384167493364015874448488315059330266761754904927335288257503122962084001 : Rat) / 128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401)
def q11EdgeS001G002082P08LogP5 : Rat := ((41664587413153768625699738448379436858747523892307354333765768253072259700461927632006717723239596823584754805105001 : Rat) / 431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001)
def q11EdgeS001G002082P08LogP6 : Rat := ((5542688893084699730055058816770504796813054845416289752349340943014240792351902465923385540253739990826089856572051164610978165749089126001 : Rat) / 1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601)
theorem q11EdgeS001G002082P08LogH6_exact : hsum (q11EdgeS001G002082P08LogY ^ 2) 6 0 = q11EdgeS001G002082P08LogH6 := by
  have hBridge1 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt2 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge6 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge8 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G002082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G002082P08LogH5_exact : hsum (q11EdgeS001G002082P08LogY ^ 2) 5 1 = q11EdgeS001G002082P08LogH5 := by
  have hBridge1 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt2 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge6 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge8 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133031171966792079021001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3364615658792974364742601 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH6)) = q11EdgeS001G002082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 5 0 q11EdgeS001G002082P08LogH6 q11EdgeS001G002082P08LogH5 q11EdgeS001G002082P08LogH6_exact hBridge32
theorem q11EdgeS001G002082P08LogH4_exact : hsum (q11EdgeS001G002082P08LogY ^ 2) 4 2 = q11EdgeS001G002082P08LogH4 := by
  have hBridge1 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt2 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge6 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge8 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P08LogH4 = N3.frac (38208052794423846723357620) (333096950220504462109517499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37010772246722718012168611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133031171966792079021001 : Int) * (1 : Int) * (37010772246722718012168611 : Int) = (133031171966792079021001 : Int) * 3364615658792974364742601 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH5) = N3.frac (133031171966792079021001) (37010772246722718012168611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37010772246722718012168611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333096950220504462109517499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37010772246722718012168611 + (133031171966792079021001 : Int) * 9) * (333096950220504462109517499 : Int) = (38208052794423846723357620 : Int) * 9 * 37010772246722718012168611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH5)) = N3.frac (38208052794423846723357620) (333096950220504462109517499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333096950220504462109517499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333096950220504462109517499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38208052794423846723357620 : Int) * 333096950220504462109517499 = (38208052794423846723357620 : Int) * 333096950220504462109517499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH5)) = q11EdgeS001G002082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 4 1 q11EdgeS001G002082P08LogH5 q11EdgeS001G002082P08LogH4 q11EdgeS001G002082P08LogH5_exact hBridge32
theorem q11EdgeS001G002082P08LogH3_exact : hsum (q11EdgeS001G002082P08LogY ^ 2) 3 3 = q11EdgeS001G002082P08LogH3 := by
  have hBridge1 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt2 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge6 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge8 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P08LogH3 = N3.frac (1156323248900772094146138426457279678720689933918239) (7845202502256652458599468213240870392283698081924293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P08LogH4 = N3.frac (38208052794423846723357620) (333096950220504462109517499) := rfl
  have hInt19 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333096950220504462109517499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1120743214608093208371352601891552913183385440274899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133031171966792079021001 : Int) * (38208052794423846723357620 : Int) * (1120743214608093208371352601891552913183385440274899 : Int) = (5082862041811269396397974937960966505329213377620 : Int) * 3364615658792974364742601 * 333096950220504462109517499 := rfl
  have hBridge23 : ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH4) = N3.frac (5082862041811269396397974937960966505329213377620) (1120743214608093208371352601891552913183385440274899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1120743214608093208371352601891552913183385440274899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7845202502256652458599468213240870392283698081924293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1120743214608093208371352601891552913183385440274899 + (5082862041811269396397974937960966505329213377620 : Int) * 7) * (7845202502256652458599468213240870392283698081924293 : Int) = (1156323248900772094146138426457279678720689933918239 : Int) * 7 * 1120743214608093208371352601891552913183385440274899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH4)) = N3.frac (1156323248900772094146138426457279678720689933918239) (7845202502256652458599468213240870392283698081924293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7845202502256652458599468213240870392283698081924293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7845202502256652458599468213240870392283698081924293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1156323248900772094146138426457279678720689933918239 : Int) * 7845202502256652458599468213240870392283698081924293 = (1156323248900772094146138426457279678720689933918239 : Int) * 7845202502256652458599468213240870392283698081924293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH4)) = q11EdgeS001G002082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 3 2 q11EdgeS001G002082P08LogH4 q11EdgeS001G002082P08LogH3 q11EdgeS001G002082P08LogH4_exact hBridge32
theorem q11EdgeS001G002082P08LogH2_exact : hsum (q11EdgeS001G002082P08LogY ^ 2) 2 4 = q11EdgeS001G002082P08LogH2 := by
  have hBridge1 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt2 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge6 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge8 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P08LogH2 = N3.frac (27165226370363149328939394783021774012069163428365088409081342157815203592288) (131980455927472788336860001361243787284838261086677612933209983085798569530465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P08LogH3 = N3.frac (1156323248900772094146138426457279678720689933918239) (7845202502256652458599468213240870392283698081924293) := rfl
  have hInt19 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7845202502256652458599468213240870392283698081924293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26396091185494557667372000272248757456967652217335522586641996617159713906093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133031171966792079021001 : Int) * (1156323248900772094146138426457279678720689933918239 : Int) * (26396091185494557667372000272248757456967652217335522586641996617159713906093 : Int) = (153827036973718332313478902154603311020302242205913164487869108131097937239 : Int) * 3364615658792974364742601 * 7845202502256652458599468213240870392283698081924293 := rfl
  have hBridge23 : ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH3) = N3.frac (153827036973718332313478902154603311020302242205913164487869108131097937239) (26396091185494557667372000272248757456967652217335522586641996617159713906093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26396091185494557667372000272248757456967652217335522586641996617159713906093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131980455927472788336860001361243787284838261086677612933209983085798569530465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26396091185494557667372000272248757456967652217335522586641996617159713906093 + (153827036973718332313478902154603311020302242205913164487869108131097937239 : Int) * 5) * (131980455927472788336860001361243787284838261086677612933209983085798569530465 : Int) = (27165226370363149328939394783021774012069163428365088409081342157815203592288 : Int) * 5 * 26396091185494557667372000272248757456967652217335522586641996617159713906093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH3)) = N3.frac (27165226370363149328939394783021774012069163428365088409081342157815203592288) (131980455927472788336860001361243787284838261086677612933209983085798569530465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131980455927472788336860001361243787284838261086677612933209983085798569530465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131980455927472788336860001361243787284838261086677612933209983085798569530465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27165226370363149328939394783021774012069163428365088409081342157815203592288 : Int) * 131980455927472788336860001361243787284838261086677612933209983085798569530465 = (27165226370363149328939394783021774012069163428365088409081342157815203592288 : Int) * 131980455927472788336860001361243787284838261086677612933209983085798569530465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH3)) = q11EdgeS001G002082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 2 3 q11EdgeS001G002082P08LogH3 q11EdgeS001G002082P08LogH2 q11EdgeS001G002082P08LogH3_exact hBridge32
theorem q11EdgeS001G002082P08LogH1_exact : hsum (q11EdgeS001G002082P08LogY ^ 2) 1 5 = q11EdgeS001G002082P08LogH1 := by
  have hBridge1 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt2 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge6 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge8 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P08LogH1 = N3.frac (151634991456862939865038022634689299188992733170345372299547241810823227600006033846699782821111253443) (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P08LogH2 = N3.frac (27165226370363149328939394783021774012069163428365088409081342157815203592288) (131980455927472788336860001361243787284838261086677612933209983085798569530465) := rfl
  have hInt19 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131980455927472788336860001361243787284838261086677612933209983085798569530465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133031171966792079021001 : Int) * (27165226370363149328939394783021774012069163428365088409081342157815203592288 : Int) * (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 : Int) = (3613821900792615130156181919733446361659359973100540205305933876699471822029103254700660977393640288 : Int) * 3364615658792974364742601 * 131980455927472788336860001361243787284838261086677612933209983085798569530465 := rfl
  have hBridge23 : ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH2) = N3.frac (3613821900792615130156181919733446361659359973100540205305933876699471822029103254700660977393640288) (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 + (3613821900792615130156181919733446361659359973100540205305933876699471822029103254700660977393640288 : Int) * 3) * (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 : Int) = (151634991456862939865038022634689299188992733170345372299547241810823227600006033846699782821111253443 : Int) * 3 * 444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH2)) = N3.frac (151634991456862939865038022634689299188992733170345372299547241810823227600006033846699782821111253443) (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151634991456862939865038022634689299188992733170345372299547241810823227600006033846699782821111253443 : Int) * 444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 = (151634991456862939865038022634689299188992733170345372299547241810823227600006033846699782821111253443 : Int) * 444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH2)) = q11EdgeS001G002082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 1 4 q11EdgeS001G002082P08LogH2 q11EdgeS001G002082P08LogH1 q11EdgeS001G002082P08LogH2_exact hBridge32
theorem q11EdgeS001G002082P08LogH0_exact : hsum (q11EdgeS001G002082P08LogY ^ 2) 0 6 = q11EdgeS001G002082P08LogH0 := by
  have hBridge1 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt2 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge6 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge8 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G002082P08LogH0 = N3.frac (1514275215388293330867590347052853348637813593177492093390425313942984946214156969471282034427059702362573455370832140430104908) (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G002082P08LogH1 = N3.frac (151634991456862939865038022634689299188992733170345372299547241810823227600006033846699782821111253443) (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465) := rfl
  have hInt19 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133031171966792079021001 : Int) * (151634991456862939865038022634689299188992733170345372299547241810823227600006033846699782821111253443 : Int) * (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 : Int) = (20172180624680981519660837016374890609427042199471995741358232370732686274292626827861219072161090606085247698480035430556443 : Int) * 3364615658792974364742601 * 444063508668210974204645522144867558482000119591734496282723923802371267333930791775997365531152839465 := rfl
  have hBridge23 : ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH1) = N3.frac (20172180624680981519660837016374890609427042199471995741358232370732686274292626827861219072161090606085247698480035430556443) (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 + (20172180624680981519660837016374890609427042199471995741358232370732686274292626827861219072161090606085247698480035430556443 : Int) * 1) * (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 : Int) = (1514275215388293330867590347052853348637813593177492093390425313942984946214156969471282034427059702362573455370832140430104908 : Int) * 1 * 1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH1)) = N3.frac (1514275215388293330867590347052853348637813593177492093390425313942984946214156969471282034427059702362573455370832140430104908) (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1514275215388293330867590347052853348637813593177492093390425313942984946214156969471282034427059702362573455370832140430104908 : Int) * 1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 = (1514275215388293330867590347052853348637813593177492093390425313942984946214156969471282034427059702362573455370832140430104908 : Int) * 1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G002082P08LogY ^ 2) * q11EdgeS001G002082P08LogH1)) = q11EdgeS001G002082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 0 5 q11EdgeS001G002082P08LogH1 q11EdgeS001G002082P08LogH0 q11EdgeS001G002082P08LogH1_exact hBridge32
theorem q11EdgeS001G002082P08LogP0_exact : (q11EdgeS001G002082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P08LogP0 := by
  have hBridge1 : q11EdgeS001G002082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G002082P08LogP1_exact : (q11EdgeS001G002082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P08LogP1 := by
  have hBridge1 : q11EdgeS001G002082P08LogP1 = N3.frac (133031171966792079021001) (3364615658792974364742601) := rfl
  have hBridge2 : q11EdgeS001G002082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt4 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge8 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge10 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133031171966792079021001 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1 * 3364615658792974364742601 := rfl
  have hBridge15 : (q11EdgeS001G002082P08LogP0 * (q11EdgeS001G002082P08LogY ^ 2)) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133031171966792079021001 : Int) * 3364615658792974364742601 = (133031171966792079021001 : Int) * 3364615658792974364742601 := rfl
  have hBridge19 : (q11EdgeS001G002082P08LogP0 * (q11EdgeS001G002082P08LogY ^ 2)) = q11EdgeS001G002082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 0 q11EdgeS001G002082P08LogP0 q11EdgeS001G002082P08LogP1 q11EdgeS001G002082P08LogP0_exact hBridge19
theorem q11EdgeS001G002082P08LogP2_exact : (q11EdgeS001G002082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P08LogP2 := by
  have hBridge1 : q11EdgeS001G002082P08LogP2 = N3.frac (17697292714858206706063517302091441902599042001) (11320638531394880892639925271631847607912984245201) := rfl
  have hBridge2 : q11EdgeS001G002082P08LogP1 = N3.frac (133031171966792079021001) (3364615658792974364742601) := rfl
  have hBridge3 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt4 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge8 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge10 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge9.trans hBridge8
  have hInt11 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11320638531394880892639925271631847607912984245201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133031171966792079021001 : Int) * (133031171966792079021001 : Int) * (11320638531394880892639925271631847607912984245201 : Int) = (17697292714858206706063517302091441902599042001 : Int) * 3364615658792974364742601 * 3364615658792974364742601 := rfl
  have hBridge15 : (q11EdgeS001G002082P08LogP1 * (q11EdgeS001G002082P08LogY ^ 2)) = N3.frac (17697292714858206706063517302091441902599042001) (11320638531394880892639925271631847607912984245201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11320638531394880892639925271631847607912984245201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11320638531394880892639925271631847607912984245201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17697292714858206706063517302091441902599042001 : Int) * 11320638531394880892639925271631847607912984245201 = (17697292714858206706063517302091441902599042001 : Int) * 11320638531394880892639925271631847607912984245201 := rfl
  have hBridge19 : (q11EdgeS001G002082P08LogP1 * (q11EdgeS001G002082P08LogY ^ 2)) = q11EdgeS001G002082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 1 q11EdgeS001G002082P08LogP1 q11EdgeS001G002082P08LogP2 q11EdgeS001G002082P08LogP1_exact hBridge19
theorem q11EdgeS001G002082P08LogP3_exact : (q11EdgeS001G002082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P08LogP3 := by
  have hBridge1 : q11EdgeS001G002082P08LogP3 = N3.frac (2354291590496958753908663202947612262956714592853878861951592560063001) (38089597670266316980334776727631684642088964238579397671922073040634507801) := rfl
  have hBridge2 : q11EdgeS001G002082P08LogP2 = N3.frac (17697292714858206706063517302091441902599042001) (11320638531394880892639925271631847607912984245201) := rfl
  have hBridge3 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt4 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge8 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge10 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge9.trans hBridge8
  have hInt11 : (11320638531394880892639925271631847607912984245201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38089597670266316980334776727631684642088964238579397671922073040634507801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17697292714858206706063517302091441902599042001 : Int) * (133031171966792079021001 : Int) * (38089597670266316980334776727631684642088964238579397671922073040634507801 : Int) = (2354291590496958753908663202947612262956714592853878861951592560063001 : Int) * 11320638531394880892639925271631847607912984245201 * 3364615658792974364742601 := rfl
  have hBridge15 : (q11EdgeS001G002082P08LogP2 * (q11EdgeS001G002082P08LogY ^ 2)) = N3.frac (2354291590496958753908663202947612262956714592853878861951592560063001) (38089597670266316980334776727631684642088964238579397671922073040634507801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38089597670266316980334776727631684642088964238579397671922073040634507801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38089597670266316980334776727631684642088964238579397671922073040634507801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2354291590496958753908663202947612262956714592853878861951592560063001 : Int) * 38089597670266316980334776727631684642088964238579397671922073040634507801 = (2354291590496958753908663202947612262956714592853878861951592560063001 : Int) * 38089597670266316980334776727631684642088964238579397671922073040634507801 := rfl
  have hBridge19 : (q11EdgeS001G002082P08LogP2 * (q11EdgeS001G002082P08LogY ^ 2)) = q11EdgeS001G002082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 2 q11EdgeS001G002082P08LogP2 q11EdgeS001G002082P08LogP3 q11EdgeS001G002082P08LogP2_exact hBridge19
theorem q11EdgeS001G002082P08LogP4_exact : (q11EdgeS001G002082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P08LogP4 := by
  have hBridge1 : q11EdgeS001G002082P08LogP4 = N3.frac (313194169435373356369384167493364015874448488315059330266761754904927335288257503122962084001) (128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401) := rfl
  have hBridge2 : q11EdgeS001G002082P08LogP3 = N3.frac (2354291590496958753908663202947612262956714592853878861951592560063001) (38089597670266316980334776727631684642088964238579397671922073040634507801) := rfl
  have hBridge3 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt4 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge8 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge10 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge9.trans hBridge8
  have hInt11 : (38089597670266316980334776727631684642088964238579397671922073040634507801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2354291590496958753908663202947612262956714592853878861951592560063001 : Int) * (133031171966792079021001 : Int) * (128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401 : Int) = (313194169435373356369384167493364015874448488315059330266761754904927335288257503122962084001 : Int) * 38089597670266316980334776727631684642088964238579397671922073040634507801 * 3364615658792974364742601 := rfl
  have hBridge15 : (q11EdgeS001G002082P08LogP3 * (q11EdgeS001G002082P08LogY ^ 2)) = N3.frac (313194169435373356369384167493364015874448488315059330266761754904927335288257503122962084001) (128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313194169435373356369384167493364015874448488315059330266761754904927335288257503122962084001 : Int) * 128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401 = (313194169435373356369384167493364015874448488315059330266761754904927335288257503122962084001 : Int) * 128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401 := rfl
  have hBridge19 : (q11EdgeS001G002082P08LogP3 * (q11EdgeS001G002082P08LogY ^ 2)) = q11EdgeS001G002082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 3 q11EdgeS001G002082P08LogP3 q11EdgeS001G002082P08LogP4 q11EdgeS001G002082P08LogP3_exact hBridge19
theorem q11EdgeS001G002082P08LogP5_exact : (q11EdgeS001G002082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P08LogP5 := by
  have hBridge1 : q11EdgeS001G002082P08LogP5 = N3.frac (41664587413153768625699738448379436858747523892307354333765768253072259700461927632006717723239596823584754805105001) (431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001) := rfl
  have hBridge2 : q11EdgeS001G002082P08LogP4 = N3.frac (313194169435373356369384167493364015874448488315059330266761754904927335288257503122962084001) (128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401) := rfl
  have hBridge3 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt4 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge8 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge10 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge9.trans hBridge8
  have hInt11 : (128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (313194169435373356369384167493364015874448488315059330266761754904927335288257503122962084001 : Int) * (133031171966792079021001 : Int) * (431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001 : Int) = (41664587413153768625699738448379436858747523892307354333765768253072259700461927632006717723239596823584754805105001 : Int) * 128156856758502445657906355597364374742279976794151369778563902973267321019893446399999239691530401 * 3364615658792974364742601 := rfl
  have hBridge15 : (q11EdgeS001G002082P08LogP4 * (q11EdgeS001G002082P08LogY ^ 2)) = N3.frac (41664587413153768625699738448379436858747523892307354333765768253072259700461927632006717723239596823584754805105001) (431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41664587413153768625699738448379436858747523892307354333765768253072259700461927632006717723239596823584754805105001 : Int) * 431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001 = (41664587413153768625699738448379436858747523892307354333765768253072259700461927632006717723239596823584754805105001 : Int) * 431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001 := rfl
  have hBridge19 : (q11EdgeS001G002082P08LogP4 * (q11EdgeS001G002082P08LogY ^ 2)) = q11EdgeS001G002082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 4 q11EdgeS001G002082P08LogP4 q11EdgeS001G002082P08LogP5 q11EdgeS001G002082P08LogP4_exact hBridge19
theorem q11EdgeS001G002082P08LogP6_exact : (q11EdgeS001G002082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P08LogP6 := by
  have hBridge1 : q11EdgeS001G002082P08LogP6 = N3.frac (5542688893084699730055058816770504796813054845416289752349340943014240792351902465923385540253739990826089856572051164610978165749089126001) (1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601) := rfl
  have hBridge2 : q11EdgeS001G002082P08LogP5 = N3.frac (41664587413153768625699738448379436858747523892307354333765768253072259700461927632006717723239596823584754805105001) (431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001) := rfl
  have hBridge3 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hInt4 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge8 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge10 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge9.trans hBridge8
  have hInt11 : (431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41664587413153768625699738448379436858747523892307354333765768253072259700461927632006717723239596823584754805105001 : Int) * (133031171966792079021001 : Int) * (1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601 : Int) = (5542688893084699730055058816770504796813054845416289752349340943014240792351902465923385540253739990826089856572051164610978165749089126001 : Int) * 431198567031345555367367823964351647338639697251953852135372895114647116865761715048606295917719657072579569313810131313001 * 3364615658792974364742601 := rfl
  have hBridge15 : (q11EdgeS001G002082P08LogP5 * (q11EdgeS001G002082P08LogY ^ 2)) = N3.frac (5542688893084699730055058816770504796813054845416289752349340943014240792351902465923385540253739990826089856572051164610978165749089126001) (1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5542688893084699730055058816770504796813054845416289752349340943014240792351902465923385540253739990826089856572051164610978165749089126001 : Int) * 1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601 = (5542688893084699730055058816770504796813054845416289752349340943014240792351902465923385540253739990826089856572051164610978165749089126001 : Int) * 1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601 := rfl
  have hBridge19 : (q11EdgeS001G002082P08LogP5 * (q11EdgeS001G002082P08LogY ^ 2)) = q11EdgeS001G002082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08LogY ^ 2) 5 q11EdgeS001G002082P08LogP5 q11EdgeS001G002082P08LogP6 q11EdgeS001G002082P08LogP5_exact hBridge19
def q11EdgeS001G002082P08LogPositive : QI := ⟨((79740204815 : Rat) / 274877906944), ((318960822741 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082P08LogPositive_exact : logPos q11EdgeS001G002082P08LogArgument q11EdgeS001G002082P08LogK = q11EdgeS001G002082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G002082P08LogArgument q11EdgeS001G002082P08LogK q11EdgeS001G002082P08LogDown q11EdgeS001G002082P08LogUp q11EdgeS001G002082P08LogY q11EdgeS001G002082P08LogH0 q11EdgeS001G002082P08LogP6 q11EdgeS001G002082P08LogPositive
    q11EdgeS001G002082P08LogDown_exact q11EdgeS001G002082P08LogUp_exact q11EdgeS001G002082P08LogY_exact q11EdgeS001G002082P08LogH0_exact q11EdgeS001G002082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P08LogDown = N3.frac (734777242275) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G002082P08LogUp = N3.frac (183694310569) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G002082P08LogY = N3.frac (-364734385501) (1834288870051) := rfl
  have hBridge7 : q11EdgeS001G002082P08LogH0 = N3.frac (1514275215388293330867590347052853348637813593177492093390425313942984946214156969471282034427059702362573455370832140430104908) (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465) := rfl
  have hBridge8 : q11EdgeS001G002082P08LogP6 = N3.frac (5542688893084699730055058816770504796813054845416289752349340943014240792351902465923385540253739990826089856572051164610978165749089126001) (1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734777242275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734777242274 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G002082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834288870051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834288870050 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364734385501 : Int) * 1 < (0 : Int) * 1834288870051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364734385500 rfl
  have hBridge16 : q11EdgeS001G002082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G002082P08LogY) = N3.frac (364734385501) (1834288870051) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364734385501) (1834288870051))
  have hInt18 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364734385501 : Int) * (1514275215388293330867590347052853348637813593177492093390425313942984946214156969471282034427059702362573455370832140430104908 : Int) * (2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715 : Int) = (-552308240164043587143127040428921792484083056319777384707042880558029621707114078606864469693414747147453187145654708818794851460344138908 : Int) * 1834288870051 * 1494103034763612349347929510036478458028386550978020097649067081572252259939864342643420815354898611756488207672352104999548465 := rfl
  have hBridge22 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0) = N3.frac (-552308240164043587143127040428921792484083056319777384707042880558029621707114078606864469693414747147453187145654708818794851460344138908) (2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-552308240164043587143127040428921792484083056319777384707042880558029621707114078606864469693414747147453187145654708818794851460344138908 : Int) * (2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715 : Int) = (-1104616480328087174286254080857843584968166112639554769414085761116059243414228157213728939386829494294906374291309417637589702920688277816 : Int) * 1 * 2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0)) = N3.frac (-1104616480328087174286254080857843584968166112639554769414085761116059243414228157213728939386829494294906374291309417637589702920688277816) (2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2661218302263147200204290573822510549920467499321599456506144358724209000225272322227915437907217818942222118093260971636110537347060998029585614143327483505651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364734385501 : Int) * (5542688893084699730055058816770504796813054845416289752349340943014240792351902465923385540253739990826089856572051164610978165749089126001 : Int) * (2661218302263147200204290573822510549920467499321599456506144358724209000225272322227915437907217818942222118093260971636110537347060998029585614143327483505651 : Int) = (2021609227442465844386732458431202220407182422217520989358500339932638974090518486456852617569956755170983261195416307855516519003022147722455896511501 : Int) * 1834288870051 * 1450817450682757242167352819663554713777239573458765106206934210044928940507053802415568107319990359789351286716363304332526429616346170229529855601 := rfl
  have hBridge32 : ((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) = N3.frac (2021609227442465844386732458431202220407182422217520989358500339932638974090518486456852617569956755170983261195416307855516519003022147722455896511501) (2661218302263147200204290573822510549920467499321599456506144358724209000225272322227915437907217818942222118093260971636110537347060998029585614143327483505651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834288870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364734385501 : Int) * (-364734385501 : Int) * (3364615658792974364742601 : Int) = (133031171966792079021001 : Int) * 1834288870051 * 1834288870051 := rfl
  have hBridge37 : (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) = N3.frac (133031171966792079021001) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G002082P08LogY ^ 2) = (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogY) := pow_two q11EdgeS001G002082P08LogY
  have hBridge39 : (q11EdgeS001G002082P08LogY ^ 2) = N3.frac (133031171966792079021001) (3364615658792974364742601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3364615658792974364742601 - (133031171966792079021001 : Int) * 1) * (3364615658792974364742601 : Int) = (3231584486826182285721600 : Int) * 1 * 3364615658792974364742601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2)) = N3.frac (3231584486826182285721600) (3364615658792974364742601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2661218302263147200204290573822510549920467499321599456506144358724209000225272322227915437907217818942222118093260971636110537347060998029585614143327483505651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3364615658792974364742601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2555998263628319446553139231982413207753032460595707521084361047320050959498109211783105429439937728982250123912863402290689378589782809542348932766374664601600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3231584486826182285721600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2021609227442465844386732458431202220407182422217520989358500339932638974090518486456852617569956755170983261195416307855516519003022147722455896511501 : Int) * 3364615658792974364742601 * (2555998263628319446553139231982413207753032460595707521084361047320050959498109211783105429439937728982250123912863402290689378589782809542348932766374664601600 : Int) = (2021609227442465844386732458431202220407182422217520989358500339932638974090518486456852617569956755170983261195416307855516519003022147722455896511501 : Int) * 2661218302263147200204290573822510549920467499321599456506144358724209000225272322227915437907217818942222118093260971636110537347060998029585614143327483505651 * (3231584486826182285721600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2))) = N3.frac (2021609227442465844386732458431202220407182422217520989358500339932638974090518486456852617569956755170983261195416307855516519003022147722455896511501) (2555998263628319446553139231982413207753032460595707521084361047320050959498109211783105429439937728982250123912863402290689378589782809542348932766374664601600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2555998263628319446553139231982413207753032460595707521084361047320050959498109211783105429439937728982250123912863402290689378589782809542348932766374664601600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1277999131814159723276569615991206603876516230297853760542180523660025479749054605891552714719968864491125061956431701145344689294891404771174466383187332300800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2021609227442465844386732458431202220407182422217520989358500339932638974090518486456852617569956755170983261195416307855516519003022147722455896511501 : Int) * (1277999131814159723276569615991206603876516230297853760542180523660025479749054605891552714719968864491125061956431701145344689294891404771174466383187332300800 : Int) = (2021609227442465844386732458431202220407182422217520989358500339932638974090518486456852617569956755170983261195416307855516519003022147722455896511501 : Int) * 1 * 2555998263628319446553139231982413207753032460595707521084361047320050959498109211783105429439937728982250123912863402290689378589782809542348932766374664601600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2)))) = N3.frac (2021609227442465844386732458431202220407182422217520989358500339932638974090518486456852617569956755170983261195416307855516519003022147722455896511501) (1277999131814159723276569615991206603876516230297853760542180523660025479749054605891552714719968864491125061956431701145344689294891404771174466383187332300800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G002082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G002082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G002082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G002082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183694310569 : Int) * 1099511627776 - (734777242275 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G002082P08LogUp - q11EdgeS001G002082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734777242275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734777242275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734777242275 : Int) = (1 : Int) * 1099511627776 * (734777242275 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G002082P08LogUp - q11EdgeS001G002082P08LogDown) / q11EdgeS001G002082P08LogDown) = N3.frac (1) (734777242275) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1277999131814159723276569615991206603876516230297853760542180523660025479749054605891552714719968864491125061956431701145344689294891404771174466383187332300800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1104616480328087174286254080857843584968166112639554769414085761116059243414228157213728939386829494294906374291309417637589702920688277816 : Int) * 1277999131814159723276569615991206603876516230297853760542180523660025479749054605891552714719968864491125061956431701145344689294891404771174466383187332300800 - (2021609227442465844386732458431202220407182422217520989358500339932638974090518486456852617569956755170983261195416307855516519003022147722455896511501 : Int) * 2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715) * (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 : Int) = (-118988716524351240573951099196340372770154957294909965028881023980281555304051324536807836945452867766970311816023837800127612594167554738065239701964190455224251 : Int) * 2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715 * 1277999131814159723276569615991206603876516230297853760542180523660025479749054605891552714719968864491125061956431701145344689294891404771174466383187332300800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2))))) = N3.frac (-118988716524351240573951099196340372770154957294909965028881023980281555304051324536807836945452867766970311816023837800127612594167554738065239701964190455224251) (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G002082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-118988716524351240573951099196340372770154957294909965028881023980281555304051324536807836945452867766970311816023837800127612594167554738065239701964190455224251 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800) * (5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000 : Int) = (1633466125772163900751732749777547234443738435373753806514521876045381887604711296448666652417732924655739776716101579793029346883534306595439208002261544712940300618371673457 : Int) * 295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2))))) + ((q11EdgeS001G002082P08LogK : Rat) * L2.lo)) = N3.frac (1633466125772163900751732749777547234443738435373753806514521876045381887604711296448666652417732924655739776716101579793029346883534306595439208002261544712940300618371673457) (5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1277999131814159723276569615991206603876516230297853760542180523660025479749054605891552714719968864491125061956431701145344689294891404771174466383187332300800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1104616480328087174286254080857843584968166112639554769414085761116059243414228157213728939386829494294906374291309417637589702920688277816 : Int) * 1277999131814159723276569615991206603876516230297853760542180523660025479749054605891552714719968864491125061956431701145344689294891404771174466383187332300800 + (2021609227442465844386732458431202220407182422217520989358500339932638974090518486456852617569956755170983261195416307855516519003022147722455896511501 : Int) * 2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715) * (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 : Int) = (-118988715590367777495531879089669976974939531466791685964386326896654398255172118506988296202386958449650290927029571127845278364918922958669007454189566266910789 : Int) * 2740616567376316468176403087621210134568091995876117593853875938591466842400224898277626261806630085106477298819224971513033061730061521715 * 1277999131814159723276569615991206603876516230297853760542180523660025479749054605891552714719968864491125061956431701145344689294891404771174466383187332300800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2))))) = N3.frac (-118988715590367777495531879089669976974939531466791685964386326896654398255172118506988296202386958449650290927029571127845278364918922958669007454189566266910789) (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734777242275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-118988715590367777495531879089669976974939531466791685964386326896654398255172118506988296202386958449650290927029571127845278364918922958669007454189566266910789 : Int) * 734777242275 + (1 : Int) * 295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800) * (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 : Int) = (-118988715589965998857784438116673236673448450252023431186106824665339535910328456703714829251350462866999574422572968958631156016760117330495444116262435170756677 : Int) * 295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 * 734777242275 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2))))) + ((q11EdgeS001G002082P08LogUp - q11EdgeS001G002082P08LogDown) / q11EdgeS001G002082P08LogDown)) = N3.frac (-118988715589965998857784438116673236673448450252023431186106824665339535910328456703714829251350462866999574422572968958631156016760117330495444116262435170756677) (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G002082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-118988715589965998857784438116673236673448450252023431186106824665339535910328456703714829251350462866999574422572968958631156016760117330495444116262435170756677 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800) * (5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000 : Int) = (1633466143594148033832441804326119908103700033277587244782604963282564955163154585901381068538728188974810327072989047161992711803566295321756999157673745621023554511928578703 : Int) * 295217799449070896076887581293968725495475249198804218685243700965465885822031613960948677100312807697449889311935722964574623227119914502141301734516273761484800 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2))))) + ((q11EdgeS001G002082P08LogUp - q11EdgeS001G002082P08LogDown) / q11EdgeS001G002082P08LogDown)) + ((q11EdgeS001G002082P08LogK : Rat) * L2.hi)) = N3.frac (1633466143594148033832441804326119908103700033277587244782604963282564955163154585901381068538728188974810327072989047161992711803566295321756999157673745621023554511928578703) (5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318960819260 : Int) * 5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000 ≤ (1633466125772163900751732749777547234443738435373753806514521876045381887604711296448666652417732924655739776716101579793029346883534306595439208002261544712940300618371673457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1296760027256129282242066680419954360004146852675311821919365394623851502793002518111505610627633621689625806822301762356558832031075353385887455464483624016618053275203141632 rfl
  have hInt115 : (1633466125772163900751732749777547234443738435373753806514521876045381887604711296448666652417732924655739776716101579793029346883534306595439208002261544712940300618371673457 : Int) * 1099511627776 < ((318960819260 : Int)+1) * 5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4334072634354872611314291300193157622255131429467407803272202998424737933204609747684176859699987985088516918396198812987042837797719402590623579205702871983381946724796858367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2))))) + ((q11EdgeS001G002082P08LogK : Rat) * L2.lo))) = N3.frac (318960819260) 1099511627776 := root129_rdn_cert (318960819260 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318960822741 : Int)-1) * 5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000 < (1633466143594148033832441804326119908103700033277587244782604963282564955163154585901381068538728188974810327072989047161992711803566295321756999157673745621023554511928578703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477881982584161857079411420087072126609618216529861670631922789621573429840277399993427711153075096038459026143292911557415822289480079083571615912841388648060778789656854527 rfl
  have hInt119 : (1633466143594148033832441804326119908103700033277587244782604963282564955163154585901381068538728188974810327072989047161992711803566295321756999157673745621023554511928578703 : Int) * 1099511627776 ≤ (318960822741 : Int) * 5630832661611001893556357980613111982259278282142719625191568393048589435997612265795682470327621606778142725218500575343601669828794755976511034670186496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4152950679026840036476946560526039855649660065612857954559645603427016006157334865802254759174546510739683699075207663786185847539314676892939418757345107351939221210343145472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2))))) + ((q11EdgeS001G002082P08LogUp - q11EdgeS001G002082P08LogDown) / q11EdgeS001G002082P08LogDown)) + ((q11EdgeS001G002082P08LogK : Rat) * L2.hi))) = N3.frac (318960822741) 1099511627776 := root129_rup_cert (318960822741 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G002082P08LogPositive.lo = N3.frac (79740204815) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G002082P08LogPositive.hi = N3.frac (318960822741) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318960819260 : Int) * 274877906944 = (79740204815 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2))))) + ((q11EdgeS001G002082P08LogK : Rat) * L2.lo))) = q11EdgeS001G002082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318960822741 : Int) * 1099511627776 = (318960822741 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G002082P08LogY * q11EdgeS001G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G002082P08LogY) * q11EdgeS001G002082P08LogP6) / ((1 : Rat) - (q11EdgeS001G002082P08LogY ^ 2))))) + ((q11EdgeS001G002082P08LogUp - q11EdgeS001G002082P08LogDown) / q11EdgeS001G002082P08LogDown)) + ((q11EdgeS001G002082P08LogK : Rat) * L2.hi))) = q11EdgeS001G002082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G002082P08LogValue : QI := ⟨((79740204815 : Rat) / 274877906944), ((318960822741 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G002082P08LogValue_exact : logI q11EdgeS001G002082P08LogArgument = q11EdgeS001G002082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G002082P08LogArgument q11EdgeS001G002082P08LogK q11EdgeS001G002082P08LogPositive q11EdgeS001G002082P08LogValue q11EdgeS001G002082P08LogK_exact q11EdgeS001G002082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P08LogArgument = N3.frac (2092806098867932837376324024503921369757681) (1565824652692350529045644796730592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565824652692350529045644796730592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565824652692350529045644796730592024999999 rfl
  have hInt7 : (0 : Int) * 1565824652692350529045644796730592025000000 < (2092806098867932837376324024503921369757681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2092806098867932837376324024503921369757680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G002082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P08LogPositive.lo = N3.frac (79740204815) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G002082P08LogPositive.hi = N3.frac (318960822741) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G002082P08LogValue.lo = N3.frac (79740204815) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G002082P08LogValue.hi = N3.frac (318960822741) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79740204815 : Int) * 274877906944 = (79740204815 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G002082P08LogPositive.lo = q11EdgeS001G002082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318960822741 : Int) * 1099511627776 = (318960822741 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G002082P08LogPositive.hi = q11EdgeS001G002082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G002082P08AtanMagnitude : Rat := ((1443638917986219441959 : Rat) / 93342237725000000000)
def q11EdgeS001G002082P08AtanReduced : Rat := ((93342237725000000000 : Rat) / 1443638917986219441959)
def q11EdgeS001G002082P08AtanRatio : Rat := ((93342237725000000000 : Rat) / 1443638917986219441959)
def q11EdgeS001G002082P08AtanDown : Rat := ((1110809229 : Rat) / 17179869184)
def q11EdgeS001G002082P08AtanUp : Rat := ((71091790657 : Rat) / 1099511627776)
def q11EdgeS001G002082P08AtanIndex : Nat := 0
theorem q11EdgeS001G002082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G002082P08AtanArgument = q11EdgeS001G002082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G002082P08AtanArgument = N3.frac (1443638917986219441959) (93342237725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (0 : Int) * 93342237725000000000 ≤ (1443638917986219441959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443638917986219441959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G002082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G002082P08AtanMagnitude = N3.frac (1443638917986219441959) (93342237725000000000) := rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1443638917986219441959 : Int) * 93342237725000000000 = (1443638917986219441959 : Int) * 93342237725000000000 := rfl
  have hBridge11 : q11EdgeS001G002082P08AtanArgument = q11EdgeS001G002082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G002082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G002082P08AtanMagnitude = q11EdgeS001G002082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G002082P08AtanMagnitude = N3.frac (1443638917986219441959) (93342237725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt5 : (1 : Int) * 93342237725000000000 < (1443638917986219441959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1350296680261219441958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G002082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93342237725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93342237725000000000 * (1443638917986219441959 : Int) = (93342237725000000000 : Int) * 1 * (1443638917986219441959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G002082P08AtanMagnitude) = N3.frac (93342237725000000000) (1443638917986219441959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G002082P08AtanReduced = N3.frac (93342237725000000000) (1443638917986219441959) := rfl
  have hInt14 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93342237725000000000 : Int) * 1443638917986219441959 = (93342237725000000000 : Int) * 1443638917986219441959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G002082P08AtanMagnitude) = q11EdgeS001G002082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G002082P08AtanIndex_exact : atIdx q11EdgeS001G002082P08AtanReduced = q11EdgeS001G002082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G002082P08AtanReduced = N3.frac (93342237725000000000) (1443638917986219441959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1443638917986219441959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443638917986219441958 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (93342237725000000000 : Int) * 8 < (1 : Int) * 1443638917986219441959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696901016186219441958 rfl
  have hBridge13 : q11EdgeS001G002082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G002082P08AtanIndex]
theorem q11EdgeS001G002082P08AtanRatio_exact : (q11EdgeS001G002082P08AtanReduced - (q11EdgeS001G002082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G002082P08AtanReduced * ((q11EdgeS001G002082P08AtanIndex : Rat) / 4)) = q11EdgeS001G002082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G002082P08AtanReduced = N3.frac (93342237725000000000) (1443638917986219441959) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G002082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G002082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G002082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G002082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93342237725000000000 : Int) * 1 - (0 : Int) * 1443638917986219441959) * (1443638917986219441959 : Int) = (93342237725000000000 : Int) * 1443638917986219441959 * 1 := rfl
  have hBridge16 : (q11EdgeS001G002082P08AtanReduced - ((q11EdgeS001G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (93342237725000000000) (1443638917986219441959) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93342237725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1443638917986219441959 * 1 := rfl
  have hBridge22 : (q11EdgeS001G002082P08AtanReduced * ((q11EdgeS001G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G002082P08AtanReduced * ((q11EdgeS001G002082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (93342237725000000000 : Int) * 1 * (1443638917986219441959 : Int) = (93342237725000000000 : Int) * 1443638917986219441959 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P08AtanReduced - ((q11EdgeS001G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P08AtanReduced * ((q11EdgeS001G002082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (93342237725000000000) (1443638917986219441959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G002082P08AtanRatio = N3.frac (93342237725000000000) (1443638917986219441959) := rfl
  have hInt35 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1443638917986219441959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (93342237725000000000 : Int) * 1443638917986219441959 = (93342237725000000000 : Int) * 1443638917986219441959 := rfl
  have hBridge38 : ((q11EdgeS001G002082P08AtanReduced - ((q11EdgeS001G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G002082P08AtanReduced * ((q11EdgeS001G002082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G002082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G002082P08AtanDown_exact : rdn q11EdgeS001G002082P08AtanRatio = q11EdgeS001G002082P08AtanDown := by
  have hBridge1 : q11EdgeS001G002082P08AtanRatio = N3.frac (93342237725000000000) (1443638917986219441959) := rfl
  have hInt2 : 0 < (1443638917986219441959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71091790656 : Int) * 1443638917986219441959 ≤ (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 938439388973629464896 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 < ((71091790656 : Int)+1) * 1443638917986219441959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505199529012589977062 rfl
  have hBridge5 : (rdn q11EdgeS001G002082P08AtanRatio) = N3.frac (71091790656) 1099511627776 := root129_rdn_cert (71091790656 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71091790656 : Int) * 17179869184 = (1110809229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G002082P08AtanRatio) = q11EdgeS001G002082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G002082P08AtanUp_exact : rup q11EdgeS001G002082P08AtanRatio = q11EdgeS001G002082P08AtanUp := by
  have hBridge1 : q11EdgeS001G002082P08AtanRatio = N3.frac (93342237725000000000) (1443638917986219441959) := rfl
  have hInt2 : 0 < (1443638917986219441959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71091790657 : Int)-1) * 1443638917986219441959 < (93342237725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938439388973629464895 rfl
  have hInt4 : (93342237725000000000 : Int) * 1099511627776 ≤ (71091790657 : Int) * 1443638917986219441959 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505199529012589977063 rfl
  have hBridge5 : (rup q11EdgeS001G002082P08AtanRatio) = N3.frac (71091790657) 1099511627776 := root129_rup_cert (71091790657 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G002082P08AtanUp = N3.frac (71091790657) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71091790657 : Int) * 1099511627776 = (71091790657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G002082P08AtanRatio) = q11EdgeS001G002082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G002082P08AtanH0 : Rat := ((861103082975252240672829348347318816588389591709855420212635845600492718134345905654255976344843318900357 : Rat) / (385 * 2 ^ 340))
def q11EdgeS001G002082P08AtanH1 : Rat := ((2914285286526728905162751427835249708013040099263297499897357474751871352258523488649 : Rat) / (1155 * 2 ^ 272))
def q11EdgeS001G002082P08AtanH2 : Rat := ((1973855009498732663921735101758983665362215353055038163888786357 : Rat) / (385 * 2 ^ 204))
def q11EdgeS001G002082P08AtanH3 : Rat := ((955130022087657437946731899413860269910775 : Rat) / (77 * 2 ^ 136))
def q11EdgeS001G002082P08AtanH4 : Rat := ((3235521882683796914447 : Rat) / (99 * 2 ^ 68))
def q11EdgeS001G002082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G002082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G002082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G002082P08AtanP1 : Rat := ((1233897143231574441 : Rat) / (1 * 2 ^ 68))
def q11EdgeS001G002082P08AtanP2 : Rat := ((1522502160075040531337070847724462481 : Rat) / (1 * 2 ^ 136))
def q11EdgeS001G002082P08AtanP3 : Rat := ((1878611065880493763866683718092527470655780304063048121 : Rat) / (1 * 2 ^ 204))
def q11EdgeS001G002082P08AtanP4 : Rat := ((2318012827433164342102107188810400336232262288913322595705628700376675361 : Rat) / (1 * 2 ^ 272))
def q11EdgeS001G002082P08AtanP5 : Rat := ((2860189405743926029912929171936342780734077735565987511199002499966782718619678709162048201 : Rat) / (1 * 2 ^ 340))
def q11EdgeS001G002082P08AtanP6 : Rat := ((3529179536848644880702167703536044986680205427687661099306369065677761035094004689445791587915992633561630641 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS001G002082P08AtanH6_exact : hsum (-q11EdgeS001G002082P08AtanDown ^ 2) 6 0 = q11EdgeS001G002082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge8 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (-1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G002082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G002082P08AtanH5_exact : hsum (-q11EdgeS001G002082P08AtanDown ^ 2) 5 1 = q11EdgeS001G002082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge8 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (-1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1233897143231574441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH6)) = q11EdgeS001G002082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P08AtanDown ^ 2) 5 0 q11EdgeS001G002082P08AtanH6 q11EdgeS001G002082P08AtanH5 q11EdgeS001G002082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ffcd20f1da16d776 : q11EdgeS001G002082P08AtanH4 = N3.frac (3235521882683796914447) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanH4_exact : hsum (-q11EdgeS001G002082P08AtanDown ^ 2) 4 2 = q11EdgeS001G002082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge8 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (-1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P08AtanH4 = N3.frac (3235521882683796914447) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_ffcd20f1da16d776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1233897143231574441 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-1233897143231574441 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH5) = N3.frac (-1233897143231574441) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-1233897143231574441 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3235521882683796914447 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH5)) = N3.frac (3235521882683796914447) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3235521882683796914447 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3235521882683796914447 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH5)) = q11EdgeS001G002082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P08AtanDown ^ 2) 4 1 q11EdgeS001G002082P08AtanH5 q11EdgeS001G002082P08AtanH4 q11EdgeS001G002082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6bad52b2b82c4e17 : q11EdgeS001G002082P08AtanH3 = N3.frac (955130022087657437946731899413860269910775) (((77 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanH3_exact : hsum (-q11EdgeS001G002082P08AtanDown ^ 2) 3 3 = q11EdgeS001G002082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge8 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (-1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P08AtanH3 = N3.frac (955130022087657437946731899413860269910775) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_6bad52b2b82c4e17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P08AtanH4 = N3.frac (3235521882683796914447) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_ffcd20f1da16d776
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1233897143231574441 : Int) * (3235521882683796914447 : Int) * (((11 * 2 ^ 136 : Nat) : Int) : Int) = (-443589023100753595161570730571287649903 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH4) = N3.frac (-443589023100753595161570730571287649903) (((11 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 136 : Nat) : Int) + (-443589023100753595161570730571287649903 : Int) * 7) * (((77 * 2 ^ 136 : Nat) : Int) : Int) = (955130022087657437946731899413860269910775 : Int) * 7 * ((11 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH4)) = N3.frac (955130022087657437946731899413860269910775) (((77 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (955130022087657437946731899413860269910775 : Int) * ((77 * 2 ^ 136 : Nat) : Int) = (955130022087657437946731899413860269910775 : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH4)) = q11EdgeS001G002082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P08AtanDown ^ 2) 3 2 q11EdgeS001G002082P08AtanH4 q11EdgeS001G002082P08AtanH3 q11EdgeS001G002082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8aaa6a4757a164e0 : q11EdgeS001G002082P08AtanH2 = N3.frac (1973855009498732663921735101758983665362215353055038163888786357) (((385 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanH2_exact : hsum (-q11EdgeS001G002082P08AtanDown ^ 2) 2 4 = q11EdgeS001G002082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge8 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (-1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P08AtanH2 = N3.frac (1973855009498732663921735101758983665362215353055038163888786357) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_8aaa6a4757a164e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P08AtanH3 = N3.frac (955130022087657437946731899413860269910775) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_6bad52b2b82c4e17
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1233897143231574441 : Int) * (955130022087657437946731899413860269910775 : Int) * (((77 * 2 ^ 204 : Nat) : Int) : Int) = (-1178532205668671109192439201065732189027747057072521840501775 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH3) = N3.frac (-1178532205668671109192439201065732189027747057072521840501775) (((77 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 204 : Nat) : Int) + (-1178532205668671109192439201065732189027747057072521840501775 : Int) * 5) * (((385 * 2 ^ 204 : Nat) : Int) : Int) = (1973855009498732663921735101758983665362215353055038163888786357 : Int) * 5 * ((77 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH3)) = N3.frac (1973855009498732663921735101758983665362215353055038163888786357) (((385 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (1973855009498732663921735101758983665362215353055038163888786357 : Int) * ((385 * 2 ^ 204 : Nat) : Int) = (1973855009498732663921735101758983665362215353055038163888786357 : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH3)) = q11EdgeS001G002082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P08AtanDown ^ 2) 2 3 q11EdgeS001G002082P08AtanH3 q11EdgeS001G002082P08AtanH2 q11EdgeS001G002082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2a41eaf6468d28fd : q11EdgeS001G002082P08AtanH1 = N3.frac (2914285286526728905162751427835249708013040099263297499897357474751871352258523488649) (((1155 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanH1_exact : hsum (-q11EdgeS001G002082P08AtanDown ^ 2) 1 5 = q11EdgeS001G002082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge8 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (-1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P08AtanH1 = N3.frac (2914285286526728905162751427835249708013040099263297499897357474751871352258523488649) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_2a41eaf6468d28fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P08AtanH2 = N3.frac (1973855009498732663921735101758983665362215353055038163888786357) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_8aaa6a4757a164e0
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1233897143231574441 : Int) * (1973855009498732663921735101758983665362215353055038163888786357 : Int) * (((385 * 2 ^ 272 : Nat) : Int) : Int) = (-2435534057373818466573526824519340893214020343319733995083677360675890137790701437 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH2) = N3.frac (-2435534057373818466573526824519340893214020343319733995083677360675890137790701437) (((385 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 272 : Nat) : Int) + (-2435534057373818466573526824519340893214020343319733995083677360675890137790701437 : Int) * 3) * (((1155 * 2 ^ 272 : Nat) : Int) : Int) = (2914285286526728905162751427835249708013040099263297499897357474751871352258523488649 : Int) * 3 * ((385 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH2)) = N3.frac (2914285286526728905162751427835249708013040099263297499897357474751871352258523488649) (((1155 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (2914285286526728905162751427835249708013040099263297499897357474751871352258523488649 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) = (2914285286526728905162751427835249708013040099263297499897357474751871352258523488649 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH2)) = q11EdgeS001G002082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P08AtanDown ^ 2) 1 4 q11EdgeS001G002082P08AtanH2 q11EdgeS001G002082P08AtanH1 q11EdgeS001G002082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8db2fba0812bae2a : q11EdgeS001G002082P08AtanH0 = N3.frac (861103082975252240672829348347318816588389591709855420212635845600492718134345905654255976344843318900357) (((385 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanH0_exact : hsum (-q11EdgeS001G002082P08AtanDown ^ 2) 0 6 = q11EdgeS001G002082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge8 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (-1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G002082P08AtanH0 = N3.frac (861103082975252240672829348347318816588389591709855420212635845600492718134345905654255976344843318900357) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_8db2fba0812bae2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G002082P08AtanH1 = N3.frac (2914285286526728905162751427835249708013040099263297499897357474751871352258523488649) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_2a41eaf6468d28fd
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1233897143231574441 : Int) * (2914285286526728905162751427835249708013040099263297499897357474751871352258523488649 : Int) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (-1198642763202380391785929671532230488443924725484650723859958270567152270016058317381858564725420673403 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH1) = N3.frac (-1198642763202380391785929671532230488443924725484650723859958270567152270016058317381858564725420673403) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 340 : Nat) : Int) + (-1198642763202380391785929671532230488443924725484650723859958270567152270016058317381858564725420673403 : Int) * 1) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (861103082975252240672829348347318816588389591709855420212635845600492718134345905654255976344843318900357 : Int) * 1 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH1)) = N3.frac (861103082975252240672829348347318816588389591709855420212635845600492718134345905654255976344843318900357) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (861103082975252240672829348347318816588389591709855420212635845600492718134345905654255976344843318900357 : Int) * ((385 * 2 ^ 340 : Nat) : Int) = (861103082975252240672829348347318816588389591709855420212635845600492718134345905654255976344843318900357 : Int) * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G002082P08AtanDown ^ 2)) * q11EdgeS001G002082P08AtanH1)) = q11EdgeS001G002082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G002082P08AtanDown ^ 2) 0 5 q11EdgeS001G002082P08AtanH1 q11EdgeS001G002082P08AtanH0 q11EdgeS001G002082P08AtanH1_exact hBridge33
theorem q11EdgeS001G002082P08AtanP0_exact : (q11EdgeS001G002082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G002082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G002082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G002082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_48572f1e3d12f09f : q11EdgeS001G002082P08AtanP1 = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanP1_exact : (q11EdgeS001G002082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G002082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G002082P08AtanP1 = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_48572f1e3d12f09f
  have hBridge2 : q11EdgeS001G002082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge10 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1233897143231574441 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P08AtanP0 * (q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1233897143231574441 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (1233897143231574441 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P08AtanP0 * (q11EdgeS001G002082P08AtanDown ^ 2)) = q11EdgeS001G002082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08AtanDown ^ 2) 0 q11EdgeS001G002082P08AtanP0 q11EdgeS001G002082P08AtanP1 q11EdgeS001G002082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1b36a883a1dbf9e7 : q11EdgeS001G002082P08AtanP2 = N3.frac (1522502160075040531337070847724462481) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanP2_exact : (q11EdgeS001G002082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G002082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G002082P08AtanP2 = N3.frac (1522502160075040531337070847724462481) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_1b36a883a1dbf9e7
  have hBridge2 : q11EdgeS001G002082P08AtanP1 = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_48572f1e3d12f09f
  have hBridge3 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge10 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1233897143231574441 : Int) * (1233897143231574441 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (1522502160075040531337070847724462481 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P08AtanP1 * (q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (1522502160075040531337070847724462481) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1522502160075040531337070847724462481 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (1522502160075040531337070847724462481 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P08AtanP1 * (q11EdgeS001G002082P08AtanDown ^ 2)) = q11EdgeS001G002082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08AtanDown ^ 2) 1 q11EdgeS001G002082P08AtanP1 q11EdgeS001G002082P08AtanP2 q11EdgeS001G002082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e628b6b79a0bfaaa : q11EdgeS001G002082P08AtanP3 = N3.frac (1878611065880493763866683718092527470655780304063048121) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanP3_exact : (q11EdgeS001G002082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G002082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G002082P08AtanP3 = N3.frac (1878611065880493763866683718092527470655780304063048121) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_e628b6b79a0bfaaa
  have hBridge2 : q11EdgeS001G002082P08AtanP2 = N3.frac (1522502160075040531337070847724462481) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_1b36a883a1dbf9e7
  have hBridge3 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge10 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1522502160075040531337070847724462481 : Int) * (1233897143231574441 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (1878611065880493763866683718092527470655780304063048121 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P08AtanP2 * (q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (1878611065880493763866683718092527470655780304063048121) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1878611065880493763866683718092527470655780304063048121 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (1878611065880493763866683718092527470655780304063048121 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P08AtanP2 * (q11EdgeS001G002082P08AtanDown ^ 2)) = q11EdgeS001G002082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08AtanDown ^ 2) 2 q11EdgeS001G002082P08AtanP2 q11EdgeS001G002082P08AtanP3 q11EdgeS001G002082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff204ed3eb5802a0 : q11EdgeS001G002082P08AtanP4 = N3.frac (2318012827433164342102107188810400336232262288913322595705628700376675361) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanP4_exact : (q11EdgeS001G002082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G002082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G002082P08AtanP4 = N3.frac (2318012827433164342102107188810400336232262288913322595705628700376675361) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_ff204ed3eb5802a0
  have hBridge2 : q11EdgeS001G002082P08AtanP3 = N3.frac (1878611065880493763866683718092527470655780304063048121) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_e628b6b79a0bfaaa
  have hBridge3 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge10 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1878611065880493763866683718092527470655780304063048121 : Int) * (1233897143231574441 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (2318012827433164342102107188810400336232262288913322595705628700376675361 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P08AtanP3 * (q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (2318012827433164342102107188810400336232262288913322595705628700376675361) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2318012827433164342102107188810400336232262288913322595705628700376675361 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (2318012827433164342102107188810400336232262288913322595705628700376675361 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P08AtanP3 * (q11EdgeS001G002082P08AtanDown ^ 2)) = q11EdgeS001G002082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08AtanDown ^ 2) 3 q11EdgeS001G002082P08AtanP3 q11EdgeS001G002082P08AtanP4 q11EdgeS001G002082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a6c90a130a5d9324 : q11EdgeS001G002082P08AtanP5 = N3.frac (2860189405743926029912929171936342780734077735565987511199002499966782718619678709162048201) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanP5_exact : (q11EdgeS001G002082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G002082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G002082P08AtanP5 = N3.frac (2860189405743926029912929171936342780734077735565987511199002499966782718619678709162048201) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_a6c90a130a5d9324
  have hBridge2 : q11EdgeS001G002082P08AtanP4 = N3.frac (2318012827433164342102107188810400336232262288913322595705628700376675361) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_ff204ed3eb5802a0
  have hBridge3 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge10 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2318012827433164342102107188810400336232262288913322595705628700376675361 : Int) * (1233897143231574441 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (2860189405743926029912929171936342780734077735565987511199002499966782718619678709162048201 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P08AtanP4 * (q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (2860189405743926029912929171936342780734077735565987511199002499966782718619678709162048201) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2860189405743926029912929171936342780734077735565987511199002499966782718619678709162048201 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (2860189405743926029912929171936342780734077735565987511199002499966782718619678709162048201 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P08AtanP4 * (q11EdgeS001G002082P08AtanDown ^ 2)) = q11EdgeS001G002082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08AtanDown ^ 2) 4 q11EdgeS001G002082P08AtanP4 q11EdgeS001G002082P08AtanP5 q11EdgeS001G002082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1fd9587233fdcc87 : q11EdgeS001G002082P08AtanP6 = N3.frac (3529179536848644880702167703536044986680205427687661099306369065677761035094004689445791587915992633561630641) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanP6_exact : (q11EdgeS001G002082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G002082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G002082P08AtanP6 = N3.frac (3529179536848644880702167703536044986680205427687661099306369065677761035094004689445791587915992633561630641) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_1fd9587233fdcc87
  have hBridge2 : q11EdgeS001G002082P08AtanP5 = N3.frac (2860189405743926029912929171936342780734077735565987511199002499966782718619678709162048201) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_a6c90a130a5d9324
  have hBridge3 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1110809229 : Int) * (1110809229 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1233897143231574441 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G002082P08AtanDown ^ 2) = (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanDown) := pow_two q11EdgeS001G002082P08AtanDown
  have hBridge10 : (q11EdgeS001G002082P08AtanDown ^ 2) = N3.frac (1233897143231574441) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2860189405743926029912929171936342780734077735565987511199002499966782718619678709162048201 : Int) * (1233897143231574441 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (3529179536848644880702167703536044986680205427687661099306369065677761035094004689445791587915992633561630641 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G002082P08AtanP5 * (q11EdgeS001G002082P08AtanDown ^ 2)) = N3.frac (3529179536848644880702167703536044986680205427687661099306369065677761035094004689445791587915992633561630641) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3529179536848644880702167703536044986680205427687661099306369065677761035094004689445791587915992633561630641 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (3529179536848644880702167703536044986680205427687661099306369065677761035094004689445791587915992633561630641 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G002082P08AtanP5 * (q11EdgeS001G002082P08AtanDown ^ 2)) = q11EdgeS001G002082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G002082P08AtanDown ^ 2) 5 q11EdgeS001G002082P08AtanP5 q11EdgeS001G002082P08AtanP6 q11EdgeS001G002082P08AtanP5_exact hBridge19
def q11EdgeS001G002082P08AtanSeries : QI := ⟨((3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619 : Rat) / (5005 * 2 ^ 442)), ((3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS001G002082P08AtanShifted : QI := ⟨((3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619 : Rat) / (5005 * 2 ^ 442)), ((3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS001G002082P08AtanPositive : QI := ⟨((1632988538358377017367139775242175468201361957696949143964771333038251802268565182506711119652805460937354118125343527014958214545912397251662407190967 : Rat) / (95462799072265625 * 2 ^ 442)), ((1632988538359363110152637621114543314272916189204161055412531816488919228802433894750346767539042326862135691497988068975182286008713285761051182839369 : Rat) / (95462799072265625 * 2 ^ 442))⟩
def q11EdgeS001G002082P08AtanValue : QI := ⟨((1656115856685 : Rat) / 1099511627776), ((1656115856687 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7e36f0fee3c6c0b4 : q11EdgeS001G002082P08AtanSeries.lo = N3.frac (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8aae2ce63d13aba : q11EdgeS001G002082P08AtanSeries.hi = N3.frac (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanSeries_exact : atser q11EdgeS001G002082P08AtanRatio = q11EdgeS001G002082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G002082P08AtanRatio q11EdgeS001G002082P08AtanDown q11EdgeS001G002082P08AtanUp q11EdgeS001G002082P08AtanH0 q11EdgeS001G002082P08AtanP6 q11EdgeS001G002082P08AtanSeries
    q11EdgeS001G002082P08AtanDown_exact q11EdgeS001G002082P08AtanUp_exact q11EdgeS001G002082P08AtanH0_exact q11EdgeS001G002082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P08AtanDown = N3.frac (1110809229) (17179869184) := rfl
  have hBridge5 : q11EdgeS001G002082P08AtanUp = N3.frac (71091790657) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G002082P08AtanH0 = N3.frac (861103082975252240672829348347318816588389591709855420212635845600492718134345905654255976344843318900357) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_8db2fba0812bae2a
  have hBridge7 : q11EdgeS001G002082P08AtanP6 = N3.frac (3529179536848644880702167703536044986680205427687661099306369065677761035094004689445791587915992633561630641) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_1fd9587233fdcc87
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (1110809229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1110809229 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G002082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1110809229 : Int) * (861103082975252240672829348347318816588389591709855420212635845600492718134345905654255976344843318900357 : Int) * (((385 * 2 ^ 374 : Nat) : Int) : Int) = (956521251689262967542308009686257638871741452718849291027869039709246358250927093879110821652257645193506686994753 : Int) * 17179869184 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanH0) = N3.frac (956521251689262967542308009686257638871741452718849291027869039709246358250927093879110821652257645193506686994753) (((385 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1110809229 : Int) * (3529179536848644880702167703536044986680205427687661099306369065677761035094004689445791587915992633561630641 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (3920245200329420309627571885393574705363554260691346078533800256634964097839013291605664191067649494056274456311985789 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanP6) = N3.frac (3920245200329420309627571885393574705363554260691346078533800256634964097839013291605664191067649494056274456311985789) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3920245200329420309627571885393574705363554260691346078533800256634964097839013291605664191067649494056274456311985789 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (3920245200329420309627571885393574705363554260691346078533800256634964097839013291605664191067649494056274456311985789 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanP6) / (13 : Rat)) = N3.frac (3920245200329420309627571885393574705363554260691346078533800256634964097839013291605664191067649494056274456311985789) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((956521251689262967542308009686257638871741452718849291027869039709246358250927093879110821652257645193506686994753 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (3920245200329420309627571885393574705363554260691346078533800256634964097839013291605664191067649494056274456311985789 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanH0) - ((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanP6) / (13 : Rat))) = N3.frac (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((956521251689262967542308009686257638871741452718849291027869039709246358250927093879110821652257645193506686994753 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (3920245200329420309627571885393574705363554260691346078533800256634964097839013291605664191067649494056274456311985789 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (3670098168043041558792177678787731182913762829169256908473554384158932537062129895858179443223199787923963913714215756226749332446065149 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanH0) + ((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanP6) / (13 : Rat))) = N3.frac (3670098168043041558792177678787731182913762829169256908473554384158932537062129895858179443223199787923963913714215756226749332446065149) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((71091790657 : Int) * 17179869184 - (1110809229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS001G002082P08AtanUp - q11EdgeS001G002082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3670098168043041558792177678787731182913762829169256908473554384158932537062129895858179443223199787923963913714215756226749332446065149 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 442 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanH0) + ((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P08AtanUp - q11EdgeS001G002082P08AtanDown)) = N3.frac (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G002082P08AtanSeries.lo = N3.frac (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_7e36f0fee3c6c0b4
  have hBridge52 : q11EdgeS001G002082P08AtanSeries.hi = N3.frac (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d8aae2ce63d13aba
  have hInt53 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanH0) - ((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanP6) / (13 : Rat))) = q11EdgeS001G002082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanH0) + ((q11EdgeS001G002082P08AtanDown * q11EdgeS001G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G002082P08AtanUp - q11EdgeS001G002082P08AtanDown)) = q11EdgeS001G002082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4b7481228104f81b : q11EdgeS001G002082P08AtanShifted.lo = N3.frac (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09c6eaf9d65a2075 : q11EdgeS001G002082P08AtanShifted.hi = N3.frac (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanShifted_exact : atanS q11EdgeS001G002082P08AtanReduced = q11EdgeS001G002082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G002082P08AtanReduced q11EdgeS001G002082P08AtanRatio q11EdgeS001G002082P08AtanIndex q11EdgeS001G002082P08AtanSeries q11EdgeS001G002082P08AtanShifted
    q11EdgeS001G002082P08AtanIndex_exact q11EdgeS001G002082P08AtanRatio_exact q11EdgeS001G002082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P08AtanSeries.lo = N3.frac (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_7e36f0fee3c6c0b4
  have hBridge5 : q11EdgeS001G002082P08AtanSeries.hi = N3.frac (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d8aae2ce63d13aba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619 : Int) * 1) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619 : Int) * 1 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G002082P08AtanSeries.lo) = N3.frac (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669 : Int) * 1) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669 : Int) * 1 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G002082P08AtanSeries.hi) = N3.frac (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G002082P08AtanShifted.lo = N3.frac (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4b7481228104f81b
  have hBridge17 : q11EdgeS001G002082P08AtanShifted.hi = N3.frac (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_09c6eaf9d65a2075
  have hInt18 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G002082P08AtanSeries.lo) = q11EdgeS001G002082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G002082P08AtanSeries.hi) = q11EdgeS001G002082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G002082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a668649c53f23793 : q11EdgeS001G002082P08AtanPositive.lo = N3.frac (1632988538358377017367139775242175468201361957696949143964771333038251802268565182506711119652805460937354118125343527014958214545912397251662407190967) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcb55bce184b5520 : q11EdgeS001G002082P08AtanPositive.hi = N3.frac (1632988538359363110152637621114543314272916189204161055412531816488919228802433894750346767539042326862135691497988068975182286008713285761051182839369) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G002082P08AtanPositive_exact : atanP q11EdgeS001G002082P08AtanMagnitude = q11EdgeS001G002082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G002082P08AtanMagnitude q11EdgeS001G002082P08AtanReduced q11EdgeS001G002082P08AtanShifted q11EdgeS001G002082P08AtanPositive
    q11EdgeS001G002082P08AtanReduced_exact q11EdgeS001G002082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P08AtanMagnitude = N3.frac (1443638917986219441959) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (1 : Int) * 93342237725000000000 < (1443638917986219441959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1350296680261219441958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G002082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G002082P08AtanShifted.lo = N3.frac (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4b7481228104f81b
  have hBridge24 : q11EdgeS001G002082P08AtanShifted.hi = N3.frac (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_09c6eaf9d65a2075
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) - (3670098168094738201351477588752642684737263126893337618445995438885802337380073661250956603939685287896632273099562537729643737263452669 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1632988538358377017367139775242175468201361957696949143964771333038251802268565182506711119652805460937354118125343527014958214545912397251662407190967 : Int) * 100000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P08AtanShifted.hi) = N3.frac (1632988538358377017367139775242175468201361957696949143964771333038251802268565182506711119652805460937354118125343527014958214545912397251662407190967) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) - (3670098168043038540203373425134092769683411076116733778536773651822452066035932286935824107182965251562536791624105332895417972217007619 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1632988538359363110152637621114543314272916189204161055412531816488919228802433894750346767539042326862135691497988068975182286008713285761051182839369 : Int) * 200000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P08AtanShifted.lo) = N3.frac (1632988538359363110152637621114543314272916189204161055412531816488919228802433894750346767539042326862135691497988068975182286008713285761051182839369) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G002082P08AtanPositive.lo = N3.frac (1632988538358377017367139775242175468201361957696949143964771333038251802268565182506711119652805460937354118125343527014958214545912397251662407190967) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_a668649c53f23793
  have hBridge46 : q11EdgeS001G002082P08AtanPositive.hi = N3.frac (1632988538359363110152637621114543314272916189204161055412531816488919228802433894750346767539042326862135691497988068975182286008713285761051182839369) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fcb55bce184b5520
  have hInt47 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (1632988538358377017367139775242175468201361957696949143964771333038251802268565182506711119652805460937354118125343527014958214545912397251662407190967 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1632988538358377017367139775242175468201361957696949143964771333038251802268565182506711119652805460937354118125343527014958214545912397251662407190967 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G002082P08AtanShifted.hi) = q11EdgeS001G002082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (1632988538359363110152637621114543314272916189204161055412531816488919228802433894750346767539042326862135691497988068975182286008713285761051182839369 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1632988538359363110152637621114543314272916189204161055412531816488919228802433894750346767539042326862135691497988068975182286008713285761051182839369 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G002082P08AtanShifted.lo) = q11EdgeS001G002082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G002082P08AtanValue_exact : atanI q11EdgeS001G002082P08AtanArgument = q11EdgeS001G002082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G002082P08AtanArgument q11EdgeS001G002082P08AtanMagnitude q11EdgeS001G002082P08AtanPositive q11EdgeS001G002082P08AtanValue
    q11EdgeS001G002082P08AtanMagnitude_exact q11EdgeS001G002082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P08AtanArgument = N3.frac (1443638917986219441959) (93342237725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93342237725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93342237724999999999 rfl
  have hInt7 : (0 : Int) * 93342237725000000000 ≤ (1443638917986219441959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443638917986219441959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G002082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G002082P08AtanPositive.lo = N3.frac (1632988538358377017367139775242175468201361957696949143964771333038251802268565182506711119652805460937354118125343527014958214545912397251662407190967) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_a668649c53f23793
  have hBridge10 : q11EdgeS001G002082P08AtanPositive.hi = N3.frac (1632988538359363110152637621114543314272916189204161055412531816488919228802433894750346767539042326862135691497988068975182286008713285761051182839369) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fcb55bce184b5520
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1656115856685 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) ≤ (1632988538358377017367139775242175468201361957696949143964771333038251802268565182506711119652805460937354118125343527014958214545912397251662407190967 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1058551370990594882657770936825755627360190504794958826613174481229650787272884442875619946744911052596191804436881245096602617049682052566653853499392 rfl
  have hInt13 : (1632988538358377017367139775242175468201361957696949143964771333038251802268565182506711119652805460937354118125343527014958214545912397251662407190967 : Int) * 1099511627776 < ((1656115856685 : Int)+1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25605802374614365169569921895817336366322586006288201412470073534113247537049638633370045641902899620795930786698823419336106380717947433346146500607 rfl
  have hBridge14 : (rdn q11EdgeS001G002082P08AtanPositive.lo) = N3.frac (1656115856685) 1099511627776 := root129_rdn_cert (1656115856685 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1656115856687 : Int)-1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) < (1632988538359363110152637621114543314272916189204161055412531816488919228802433894750346767539042326862135691497988068975182286008713285761051182839369 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1058614681346292156499163251681782718388992053297209747199581468340768146139722665023300074415352416585982629741203836343018250756429024564806726713343 rfl
  have hInt17 : (1632988538359363110152637621114543314272916189204161055412531816488919228802433894750346767539042326862135691497988068975182286008713285761051182839369 : Int) * 1099511627776 ≤ (1656115856687 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25542492018917091328177607039790245337521037504037280826063086422995888670211416485689917971461535631005105482376232172920472673970975435193273286656 rfl
  have hBridge18 : (rup q11EdgeS001G002082P08AtanPositive.hi) = N3.frac (1656115856687) 1099511627776 := root129_rup_cert (1656115856687 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G002082P08AtanValue.lo = N3.frac (1656115856685) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G002082P08AtanValue.hi = N3.frac (1656115856687) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1656115856685 : Int) * 1099511627776 = (1656115856685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G002082P08AtanPositive.lo) = q11EdgeS001G002082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1656115856687 : Int) * 1099511627776 = (1656115856687 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G002082P08AtanPositive.hi) = q11EdgeS001G002082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G002082P08 : EV := ⟨⟨((-960962258731 : Rat) / 1099511627776), ((-960962256721 : Rat) / 1099511627776)⟩, ⟨((79740204815 : Rat) / 549755813888), ((318960822741 : Rat) / 2199023255552)⟩, ⟨((1656115856685 : Rat) / 1099511627776), ((1656115856687 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G002082P08AtU_exact : edge q11EdgeS001G002082P08U q11EdgeS001G002082Y = q11EdgeS001G002082P08 := by
  refine q11Edge082_exact q11EdgeS001G002082P08U q11EdgeS001G002082Y q11EdgeS001G002082P08LogArgument q11EdgeS001G002082P08AtanArgument q11EdgeS001G002082P08LogValue q11EdgeS001G002082P08AtanValue q11EdgeS001G002082P08
    q11EdgeS001G002082P08LogArgument_exact q11EdgeS001G002082P08AtanArgument_exact q11EdgeS001G002082P08LogValue_exact q11EdgeS001G002082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G002082P08U = N3.frac (1443638917986219441959) (1251329154416355205000) := rfl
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
  have hInt18 : (0 : Int) * 1251329154416355205000 ≤ (1443638917986219441959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443638917986219441959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G002082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250265830883271041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250265830883271040 rfl
  have hInt22 : (0 : Int) * 250265830883271041 ≤ (18668447545000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18668447545000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G002082P08LogValue.lo = N3.frac (79740204815) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G002082P08LogValue.hi = N3.frac (318960822741) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79740204815 : Int) * (549755813888 : Int) = (79740204815 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.lo) = N3.frac (79740204815) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318960822741 : Int) * (2199023255552 : Int) = (318960822741 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.hi) = N3.frac (318960822741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G002082P08AtanValue.lo = N3.frac (1656115856685) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G002082P08AtanValue.hi = N3.frac (1656115856687) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79740204815 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470015609073 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470015609073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1443638917986219441959 : Int) * (-470015609073 : Int) * (687925477727946185343280087040000 : Int) = (-678532825318779625632993557294007 : Int) * 1251329154416355205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.lo) - (1 : Rat))) = N3.frac (-678532825318779625632993557294007) (687925477727946185343280087040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18668447545000000 : Int) * (1656115856685 : Int) * (4299534235799663658395500544 : Int) = (483079874983854063880078125 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G002082Y * q11EdgeS001G002082P08AtanValue.lo) = N3.frac (483079874983854063880078125) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687925477727946185343280087040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-678532825318779625632993557294007 : Int) * 4299534235799663658395500544 + (483079874983854063880078125 : Int) * 687925477727946185343280087040000) * (687925477727946185343280087040000 : Int) = (-601240045321362975412181057294007 : Int) * 687925477727946185343280087040000 * 4299534235799663658395500544 := rfl
  have hBridge57 : ((q11EdgeS001G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P08AtanValue.lo)) = N3.frac (-601240045321362975412181057294007) (687925477727946185343280087040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318960822741 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880062432811 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880062432811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251329154416355205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1443638917986219441959 : Int) * (-1880062432811 : Int) * (2751701910911784741373120348160000 : Int) = (-2714131296249811429021944351716749 : Int) * 1251329154416355205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2714131296249811429021944351716749) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250265830883271041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18668447545000000 : Int) * (1656115856687 : Int) * (4299534235799663658395500544 : Int) = (483079874984437452865859375 : Int) * 250265830883271041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G002082Y * q11EdgeS001G002082P08AtanValue.hi) = N3.frac (483079874984437452865859375) (4299534235799663658395500544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4299534235799663658395500544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751701910911784741373120348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2714131296249811429021944351716749 : Int) * 4299534235799663658395500544 + (483079874984437452865859375 : Int) * 2751701910911784741373120348160000) * (2751701910911784741373120348160000 : Int) = (-2404960176259771459187794351716749 : Int) * 2751701910911784741373120348160000 * 4299534235799663658395500544 := rfl
  have hBridge77 : ((q11EdgeS001G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P08AtanValue.hi)) = N3.frac (-2404960176259771459187794351716749) (2751701910911784741373120348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687925477727946185343280087040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-960962258731 : Int) * 687925477727946185343280087040000 ≤ (-601240045321362975412181057294007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641582066707740210566325566701568 rfl
  have hInt80 : (-601240045321362975412181057294007 : Int) * 1099511627776 < ((-960962258731 : Int)+1) * 687925477727946185343280087040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46343411020205974776954520338431 rfl
  have hBridge81 : (rdn ((q11EdgeS001G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P08AtanValue.lo))) = N3.frac (-960962258731) 1099511627776 := root129_rdn_cert (-960962258731 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751701910911784741373120348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-960962256721 : Int)-1) * 2751701910911784741373120348160000 < (-2404960176259771459187794351716749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191273217280332271510587258699775 rfl
  have hInt84 : (-2404960176259771459187794351716749 : Int) * 1099511627776 ≤ (-960962256721 : Int) * 2751701910911784741373120348160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2560428693631452469862533089460224 rfl
  have hBridge85 : (rup ((q11EdgeS001G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P08AtanValue.hi))) = N3.frac (-960962256721) 1099511627776 := root129_rup_cert (-960962256721 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G002082P08.g.lo = N3.frac (-960962258731) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-960962258731 : Int) * 1099511627776 = (-960962258731 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P08AtanValue.lo))) = q11EdgeS001G002082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G002082P08.g.hi = N3.frac (-960962256721) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-960962256721 : Int) * 1099511627776 = (-960962256721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G002082Y * q11EdgeS001G002082P08AtanValue.hi))) = q11EdgeS001G002082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G002082P08.l.lo = N3.frac (79740204815) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79740204815 : Int) * 549755813888 = (79740204815 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.lo) = q11EdgeS001G002082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G002082P08.l.hi = N3.frac (318960822741) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318960822741 : Int) * 2199023255552 = (318960822741 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G002082P08LogValue.hi) = q11EdgeS001G002082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G002082P08.a.lo = N3.frac (1656115856685) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1656115856685 : Int) * 1099511627776 = (1656115856685 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G002082P08AtanValue.lo = q11EdgeS001G002082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G002082P08.a.hi = N3.frac (1656115856687) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1656115856687 : Int) * 1099511627776 = (1656115856687 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G002082P08AtanValue.hi = q11EdgeS001G002082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G002082P08_exact : edge (q11EdgeS001G002082X - pinnedEdge 8) q11EdgeS001G002082Y = q11EdgeS001G002082P08 := by
  rw [q11EdgeS001G002082P08U_exact]
  exact q11EdgeS001G002082P08AtU_exact

end Li2Lean.P0.Q11Data
end
